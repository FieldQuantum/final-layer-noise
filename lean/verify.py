"""Strict verification shared by both entry points. Run inside the pinned Lake environment."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
BAND = "BandNoiseAudit"
BAND_DIR = Path("../proof-optimizations/2026-12-24_214417")
BAND_REPORTS = ["BandAudit." + name for name in (
    "band_comparison", "bit_extension", "flags_independent", "row_column_discount",
    "window_budget", "contraction", "iterate_tree", "one_target", "sum_target_bounds",
    "physical_rows", "choose_c", "combine", "short_window", "precision",
)]
# Historical inputs, including the negative controls, from a445848.
LEGACY_SHA256 = "68f9e722e430c9c743b5d4486d39b7786813191f48e1e44fbfe577aade3777f6"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|opaque|constant|sorryAx|implemented_by|extern|"
    r"native_decide|partial|run_cmd|run_tac|run_elab|run_meta|elab|elab_rules|macro|"
    r"macro_rules|syntax|initialize|builtin_initialize)\b"
    r"|#(guard_msgs|eval|run|exit)\b"
)
# Each finite, declaration-local budget may occur at most once in its own module.
# The repaired branch (370a241) shares Pauli, Transfer and EdgeCoefficients.
BUDGETS = {
    "FinalLayer.Pauli": (1000000,),
    "FinalLayer.Transfer": (800000,),
    "FinalLayer.EdgeCoefficients": (1600000,),
    "Unconditional.BackwardWitness": (1000000, 1200000),
    "Unconditional.DepthThreshold": (600000,),
    "Unconditional.ForwardSchedule": (2000000,),
    "Unconditional.GrowingRegion": (2000000,),
    "Unconditional.RowSampler": (400000, 2000000),
    "Unconditional.SingleSiteBridge": (1200000,),
    "Unconditional.TerminalBridge": (4000000,),
    "Unconditional.MainTheorems": (400000,),
}


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                out.append(" ")
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    if block_depth or in_string:
        raise ValueError("Unterminated Lean comment or string")
    return "".join(out)


def source_path(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def inspect_source(module: str, source: str) -> tuple[str, list[str]]:
    code = strip_lean_comments_and_strings(source)
    match = FORBIDDEN.search(code)
    if match:
        line = 1 + code.count("\n", 0, match.start())
        raise ValueError(f"{module}:{line}: forbidden token {match.group()}")
    imports = []
    budgets = {f"set_option maxHeartbeats {value} in" for value in BUDGETS.get(module, ())}
    for line in code.splitlines():
        line = line.strip()
        if re.search(r"\bset_option\b", line):
            if line == "set_option autoImplicit false":
                continue
            if line not in budgets:
                raise ValueError(f"{module}: unexpected option: {line}")
            budgets.remove(line)
        if re.search(r"#(?:print|check|reduce|synth)\b", line):
            if module not in ("FinalLayer", BAND) or not re.fullmatch(r"#print axioms [\w.]+", line):
                raise ValueError(f"{module}: unexpected diagnostic command: {line}")
        if re.search(r"\bimport\b", line):
            match = re.fullmatch(r"import\s+([\w.]+)", line)
            if not match:
                raise ValueError(f"{module}: expected one import per line: {line}")
            imports.append(match.group(1))
    if len(imports) != len(set(imports)):
        raise ValueError(f"{module}: duplicate imports")
    return code, imports


def inventory(libraries: list[str], root: Path = ROOT):
    sources, graph, codes = {}, {}, {}
    for lib in libraries:
        if lib == BAND:
            source = root / BAND_DIR / source_path(BAND)
            if source.is_symlink() or BAND in sources:
                raise ValueError(f"Ambiguous module: {source}")
            sources[BAND] = source.read_bytes()
            codes[BAND], graph[BAND] = inspect_source(BAND, sources[BAND].decode())
            continue
        paths = [root / source_path(lib), *sorted((root / lib).rglob("*.lean"))]
        for path in paths:
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            if path.is_symlink() or name in sources or path != root / source_path(name):
                raise ValueError(f"Ambiguous module: {path}")
            sources[name] = path.read_bytes()
            codes[name], graph[name] = inspect_source(name, sources[name].decode())
        manifest = {n for n in sources if n.startswith(lib + ".")}
        listed = set(graph[lib])
        if listed != manifest:
            raise ValueError(f"{lib}.lean: unlisted {sorted(manifest-listed)}, missing {sorted(listed-manifest)}")
    for name, imports in graph.items():
        missing = [dep for dep in imports if dep not in sources and not dep.startswith("Mathlib.")]
        if missing:
            raise ValueError(f"{name}: unknown dependencies {missing}")
        graph[name] = {dep for dep in imports if dep in sources}
    return sources, graph, codes


# These files are independently compiled or executed, outside the proof imports.
CONTRACTS = ("Contracts.lean", "ArxivStatements.lean")
AUDIT_SOURCES = (*CONTRACTS, "SweepSmoke.lean", "ColumnSmoke.lean", "ReleaseSmoke.lean",
                 "DepthCheck.lean", "Trace.lean")


def check_coverage(sources, root: Path = ROOT) -> None:
    """A new proof outside the listed libraries must not silently bypass the joint audit."""
    expected = {source_path(n) for n in sources if n != BAND}
    expected.update(Path("audit") / f for f in ("Replay.lean", *AUDIT_SOURCES))
    actual = {p.relative_to(root) for base in root.iterdir() if base.name != ".lake"
              for p in ([base] if base.is_file() else base.rglob("*.lean")) if p.suffix == ".lean"}
    band = (root / BAND_DIR / source_path(BAND)).resolve()
    extras = set((root.parent / "proof-optimizations").rglob("*.lean"))
    if (root.parent / ".git").exists():
        # Catch tracked proofs elsewhere without inspecting unrelated, untracked research.
        tracked = run(["git", "-C", str(root.parent), "ls-files", "-z", "--", "*.lean"])
        extras.update(root.parent / name for name in tracked.split("\0")
                      if name and not (root.parent / name).is_relative_to(root))
    if expected != actual or extras != {band}:
        raise ValueError(f"Unaccounted Lean sources: {sorted((expected ^ actual) | (extras ^ {band}))}")


def run(cmd, *, env=None, stdin=None) -> str:
    result = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, text=True, capture_output=True)
    if result.returncode or result.stderr:
        raise ValueError(f"{cmd[:4]} failed ({result.returncode})\n{result.stdout}{result.stderr}")
    return result.stdout


def fingerprint(files: dict[str, bytes]) -> str:
    digest = hashlib.sha256()
    for name, content in sorted(files.items()):
        digest.update(name.encode() + b"\0" + content + b"\0")
    return digest.hexdigest()


def legacy_check(sources: dict[str, bytes]) -> None:
    original = {k: v for k, v in sources.items() if k.split(".")[0] == "FinalLayer"}
    if fingerprint(original) != LEGACY_SHA256:
        raise ValueError("Historical FinalLayer sources differ from a445848")


def controls(joint: bool) -> dict[str, bytes]:
    names = ["verify.py", "audit/Replay.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    if joint:
        names.extend(["verify_paper.py", "check_arxiv.py", "audit/arxiv.json"])
        names.extend(f"audit/{f}" for f in AUDIT_SOURCES)
    files = {name: (ROOT / name).read_bytes() for name in names}
    if joint:
        import manuscript
        files["manuscript.py"] = (ROOT / "manuscript.py").read_bytes()
        files.update(manuscript.read_inputs())
        import arxiv_s3
        files.update(arxiv_s3.read_inputs())
        import arxiv_full
        files.update(arxiv_full.read_inputs())
    return files


def dependencies() -> list[str]:
    version = run(["lean", "--version"]).strip()
    pin = (ROOT / "lean-toolchain").read_text().strip()
    if pin != "leanprover/lean4:v4.19.0" or "version 4.19.0," not in version:
        raise ValueError(f"Expected Lean 4.19.0, got {pin}, {version}")
    print(version, flush=True)
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if len({p["name"] for p in packages}) != len(packages):
        raise ValueError("Duplicate package name")
    paths = []
    for package in packages:
        name, rev = package["name"], package["rev"]
        if not re.fullmatch(r"[a-zA-Z0-9_-]+", name) or package["type"] != "git":
            raise ValueError(f"Unexpected dependency: {name}")
        checkout = ROOT / ".lake" / "packages" / name
        git = ["git", "-C", str(checkout)]
        if run(git + ["rev-parse", "HEAD"]).strip() != rev or run(
            git + ["status", "--porcelain", "--untracked-files=no"]
        ):
            raise ValueError(f"{name} differs from the locked checkout {rev}")
        if name == "mathlib" and rev != "c44e0c8ee63ca166450922a373c7409c5d26b00b":
            raise ValueError(f"Unexpected mathlib revision: {rev}")
        paths.append(str(checkout / ".lake/build/lib/lean"))
    if sum(p["name"] == "mathlib" for p in packages) != 1:
        raise ValueError("Expected exactly one mathlib checkout")
    print(f"Checked {len(paths)} dependency revisions and tracked files.", flush=True)
    # Never inherit project objects, editor paths or an unrelated LEAN_PATH.
    return paths + [run(["lean", "--print-libdir"]).strip()]


def check_reports(output: str, expected: list[str]) -> None:
    names = []
    # Lean wraps long #print axioms lists after commas. Join continuations
    # only there. Every axiom, report and newline outside a list is checked.
    for line in output.replace(",\n ", ", ").splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        if not m:
            raise ValueError(f"Unexpected audit output: {line!r}")
        names.append(m[1])
        extra = {a.strip() for a in (m[2] or "").split(",") if a.strip()} - STANDARD
        if extra:
            raise ValueError(f"{m[1]} has additional axiom dependencies: {sorted(extra)}")
    if not expected or names != expected or len(names) != len(set(names)):
        raise ValueError("Missing, reordered or duplicate axiom reports")


def rebuild(graph, out: Path, env, jobs: int, *, report_root: str | None = "FinalLayer") -> str:
    """Compile a file only after all its project imports have completed successfully."""
    def compile_module(name):
        path = source_path(name)
        obj = (out / path).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        # Only the input lives outside lean/. Keep output under the temporary root.
        extra = ["-R", str(BAND_DIR)] if name == BAND else []
        src = BAND_DIR / path if name == BAND else path
        # The worker pool controls parallelism between modules. Some of the
        # independent kernel reductions in the S11 certificate are large.
        result = run(["lean", "-j1", "-DwarningAsError=true", *extra, "-o", str(obj), str(src)], env=env)
        if name == BAND:
            check_reports(result, BAND_REPORTS)
            result = ""
        if not obj.is_file() or (name != "FinalLayer" and result):
            raise ValueError(f"{path}: missing object or unexpected output\n{result}")
        return result

    pending, done, running = dict(graph), {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for name in list(pending):
                if len(running) < jobs and pending[name] <= done.keys():
                    running[pool.submit(compile_module, name)] = name
                    del pending[name]
            if not running:
                raise ValueError(f"Cyclic imports: {sorted(pending)}")
            for task in wait(running, return_when=FIRST_COMPLETED)[0]:
                name = running.pop(task)
                done[name] = task.result()
                print(f"[{len(done)}/{len(graph)}] {name}", flush=True)
    return done[report_root] if report_root is not None else ""


def check_replay(output: str, modules: int, paths: dict[str, tuple[str, ...]] | None = None) -> None:
    lines = output.splitlines()
    expected = [f"Dependency check: {root} uses #[{', '.join(deps)}]"
                for root, deps in (paths or {}).items()]
    match = re.fullmatch(r"(\d+) modules, ([1-9]\d*) constants, [1-9]\d* theorem constants",
                         lines[0] if lines else "")
    if (not match or int(match[1]) != modules or len(lines) != len(expected) + 5 or
            not re.fullmatch(r"Compiler helpers excluded from replay: \d+", lines[1]) or
            not re.fullmatch(r"Identical shared equational theorem records: \d+", lines[2]) or
            not re.fullmatch(r"Axioms: #\[[^\]]*\]", lines[3]) or
            lines[4:-1] != expected or
            lines[-1] != f"Kernel replay passed for {match[2]} constants"):
        raise ValueError(f"Incomplete or unexpected replay output: {output}")
    axioms = set(lines[3].removeprefix("Axioms: #[").removesuffix("]").split(", "))
    if axioms != STANDARD:
        raise ValueError(f"Unexpected project axiom set: {axioms}")


def main(headlines: list[str] | None = None, paths: dict[str, tuple[str, ...]] | None = None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=3, help="concurrent modules (default 3)")
    if headlines is not None:
        parser.add_argument("--arxiv-source", type=Path, help="check the full arXiv source map against an Overleaf zip or directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    libs = ["FinalLayer"] + ([BAND, "Paper", "Unconditional"] if headlines is not None else [])
    try:
        joint = headlines is not None
        config = controls(joint)
        deps = dependencies()
        sources, graph, codes = inventory(libs)
        if joint:
            import manuscript
            manuscript.validate(config)
            import arxiv_s3
            arxiv_s3.validate(config, args.arxiv_source)
            import arxiv_full
            arxiv_full.validate(config, args.arxiv_source)
            check_coverage(sources)
            legacy_check(sources)
            import check_arxiv
            check_arxiv.validate(json.loads(config["audit/arxiv.json"]))
            for name in AUDIT_SOURCES:
                inspect_source("Audit." + Path(name).stem, config[f"audit/{name}"].decode())
            arxiv_full.check_contracts(config["audit/ArxivStatements.lean"].decode(), paths)
            print("Historical FinalLayer sources match a445848.", flush=True)
        print(f"Scanned {len(sources)} files. Lean source SHA256 {fingerprint(sources)}", flush=True)
        print(f"Verifier and environment SHA256 {fingerprint(config)}", flush=True)
        expected = ["FinalLayer." + t for mod in re.findall(r"^import (FinalLayer\.\w+)$", codes["FinalLayer"], re.M)
                    for t in re.findall(r"^theorem (\S+)", codes[mod], re.M)]
        with tempfile.TemporaryDirectory(prefix="final-layer-") as folder:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, *deps]), LEAN_ABORT_ON_PANIC="1")
            reports = rebuild(graph, Path(folder), env, args.jobs)
            check_reports(reports, expected)
            print(f"FinalLayer public theorem reports: {len(expected)}", flush=True)
            if headlines is not None:
                print(f"Band audit inline reports: {len(BAND_REPORTS)}", flush=True)
                # Keep the unconditional branch's per-theorem audit, including the
                # replacements for statements that used the old interfaces.
                repaired = ["FinalLayer.Repaired." + t for mod in sorted(graph["Unconditional"])
                            for t in re.findall(r"^theorem (\S+)", codes[mod], re.M)]
                checks = headlines + [n for n in repaired if n not in headlines]
                script = "import Paper\nimport Unconditional\n" + "".join(f"#print axioms {n}\n" for n in checks)
                check_reports(run(["lean", "-j1", "-DwarningAsError=true", "--stdin"], env=env, stdin=script), checks)
                print(f"Unconditional public theorem reports: {len(repaired)}", flush=True)
                print(f"Paper, band and Unconditional named regression checks: {len(headlines)}", flush=True)
                print(manuscript.check(config, run, env), flush=True)
                print(arxiv_s3.check(config, run, env, args.arxiv_source), flush=True)
                print(arxiv_full.check(config, run, env, args.arxiv_source), flush=True)
                for contract in CONTRACTS:
                    report = run(["lean", "-j1", "-DwarningAsError=true", f"audit/{contract}"], env=env)
                    if report:
                        raise ValueError(f"Unexpected output from {contract}: {report}")
                print("Statement and boundary checks passed.", flush=True)
                smoke = run(["lean", "-j1", "-DwarningAsError=true", "--run", "audit/SweepSmoke.lean"], env=env)
                if smoke.splitlines() != [
                    "Both expansions passed at 65 dyadic tolerances.",
                    "Integer sweep passed all four joint seeds and both marginal seeds.",
                    "Full readout passed 256 seed pairs and threshold endpoints.",
                    "Repeated wire pair passed in both circuits.",
                    "Single-site effects, empty inputs and zero-weight transitions passed.",
                    "Three joint event implementations agreed on reversed horizontal wires.",
                    "Last-touch rotations passed all 64 entries and signed rounding ties.",
                ]:
                    raise ValueError(f"Unexpected sampler output: {smoke}")
                print(smoke, end="", flush=True)
                column = run(["lean", "-j1", "-DwarningAsError=true", "--run", "audit/ColumnSmoke.lean"], env=env)
                if column.splitlines() != ["Column sweep passed 6 events, 4 draws, masked readout, "
                                           "a binary sample and 289 signed input pairs."]:
                    raise ValueError(f"Unexpected column sampler output: {column}")
                print(column, end="", flush=True)
                release = run(["lean", "-j1", "-DwarningAsError=true", "--run", "audit/ReleaseSmoke.lean"], env=env)
                if release.splitlines() != ["Finite inputs passed 70 signed conversions and 32 three-sweep runs."]:
                    raise ValueError(f"Unexpected finite-input sampler output: {release}")
                print(release, end="", flush=True)
                depth = run(["lean", "-j1", "-DwarningAsError=true", "--run", "audit/DepthCheck.lean"], env=env)
                if depth.splitlines() != [
                    "Four-site reference passed 8 branch combinations at depth 4.",
                    "Signed Hadamard pairs passed all 16 masks with and without cancellation.",
                    "Four-site reference passed full replacement and retention at depth 550.",
                ]:
                    raise ValueError(f"Unexpected finite-input reference output: {depth}")
                print(depth, end="", flush=True)
                name = "Paper.Seeded.ColumnTheorem.polynomial_time"
                trace = run(["lean", "-j1", "-DwarningAsError=true", "--run",
                             "audit/Trace.lean", name], env=env)
                record = json.loads(trace)
                if (record["name"] != name or record["module"] != "Paper.Seeded.ColumnTheorem"
                        or not record["is_theorem"] or "Paper.Seeded.ColumnTheorem.mean" not in record["body_refs"]):
                    raise ValueError("Unexpected declaration trace for the seeded sampler")
                print("Seeded sampler declaration trace passed.", flush=True)
            print("Auditing declarations and replaying proofs in the kernel...", flush=True)
            audit = run(["lean", "-j1", "-DwarningAsError=true", "--run", "audit/Replay.lean", *sorted(sources)], env=env)
            check_replay(audit, len(sources), paths)
            print(audit, end="")
            if inventory(libs)[0] != sources or controls(joint) != config:
                raise ValueError("Sources or verifier inputs changed during verification")
            if joint:
                check_coverage(sources)
    except (OSError, ValueError, KeyError) as exc:
        raise SystemExit(f"Verification failed: {exc}") from exc
    print(f"Verified {' + '.join(libs)} in an empty project output directory.")


if __name__ == "__main__":
    main()
