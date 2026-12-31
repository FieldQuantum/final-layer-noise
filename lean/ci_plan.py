"""Bounded CI for the Lean project. Run in lean/ with python3 -B ci_plan.py.

Planning is offline. --compile fetches only the selected external imports
and checks them and their project users in a fresh output directory.
For the full proof audit use verify_paper.py instead.
"""
from __future__ import annotations

import argparse
import os
from concurrent.futures import ThreadPoolExecutor, wait
from dataclasses import dataclass
from fractions import Fraction
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import tempfile
from time import monotonic

import verify
import verify_paper


LIMIT = 64  # Includes all internal dependencies, not just changed files.
DEPTH = "Paper.DepthNumbers"
COUNT_CERTIFICATE = "Paper.DepthCountCertificate"
LOCKS = {"lean/" + f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
PLANNER = {"lean/ci_plan.py", "lean/test_ci_plan.py"}
CONTROLS = LOCKS | PLANNER | {
    ".github/workflows/lean.yml", "lean/verify.py", "lean/verify_paper.py", "lean/test_verify.py",
}
DEPTH_INPUTS = CONTROLS | {"lean/test_depth.py", "paper/verify_depth_550.py", "paper/SM.tex"}
SHA = re.compile(r"[0-9a-f]{40}")
MODULE = re.compile(r"\w+(?:\.\w+)*")
REPO = verify.ROOT.parent


def declarations(code: str):
    """Conservative source lint for this project's public declaration syntax.

    Input has already been stripped of comments and strings by verify.py.
    Lean's type, range and axiom checks remain part of the full audit.
    """
    stack = []
    for line in code.splitlines():
        text = line.strip()
        if m := re.fullmatch(r"namespace ([\w.]+)", text):
            stack.append(m[1])
        elif re.fullmatch(r"(?:noncomputable )?section(?: [\w.]+)?", text):
            stack.append("")
        elif re.fullmatch(r"end(?: [\w.]+)?", text):
            if not stack:
                raise ValueError(f"Unmatched scope terminator {text!r}")
            stack.pop()
        elif m := re.match(r"(?:@\[[^\]]+\]\s+)*(?:noncomputable )?(theorem|lemma|def)\s+([\w'.]+)", text):
            yield ".".join(a for a in [*stack, m[2]] if a), m[1]


def check_names(codes, rows, headlines):
    names = {}
    for module, code in codes.items():
        for name, kind in declarations(code):
            if name in names:
                raise ValueError(f"Duplicate public declaration {name}")
            names[name] = (module, kind)
    indexed = {name for row in rows for name in row.names}
    invalid = {n for n in indexed if n not in names or names[n][1] == "def"
               or names[n][0] == "Paper.VacuityAudit" or n.startswith("Paper.VacuityAudit.")}
    missing = set(headlines) - names.keys()
    if invalid or missing:
        raise ValueError(f"Invalid source references {sorted(invalid)}, missing entry points {sorted(missing)}")
    return len(indexed)


def lint(sources, codes):
    import arxiv_full
    import arxiv_s3
    import manuscript

    verify.check_coverage(sources)
    verify.legacy_check(sources)
    files = verify.controls(True)
    for path, content in files.items():
        if path.startswith("audit/") and path.endswith(".lean") and path != "audit/Replay.lean":
            verify.inspect_source(path, content.decode())
    v2, _, _ = manuscript.validate(files)
    s3 = arxiv_s3.validate(files)
    full = arxiv_full.validate(files)
    arxiv_full.check_contracts(files["audit/ArxivStatements.lean"].decode(), verify_paper.PATHS)
    n = check_names(codes, [*v2, *s3, *full], verify_paper.HEADLINE_THEOREMS)
    print(f"Source lint: {len(sources)} project modules, {n} distinct indexed theorem names. "
          "arXiv map only. No TeX export or kernel replay in this step.")


def git_paths(base: str) -> set[str] | None:
    """Compare the checkout to an event commit. Missing history means unknown scope."""
    if not base or base == "0" * 40:
        return None
    if not SHA.fullmatch(base):
        raise ValueError("Expected a full Git commit SHA")
    result = subprocess.run(["git", "diff", "--no-ext-diff", "--no-renames", "--name-only",
                             "-z", base, "HEAD", "--"], cwd=REPO, stdout=subprocess.PIPE)
    if result.returncode:
        return None
    return set(os.fsdecode(p) for p in result.stdout.split(b"\0") if p)


def previous_paths() -> set[str]:
    """Keep the last proof edit in scope across follow-up CI and documentation commits."""
    last = subprocess.run(["git", "log", "-1", "--first-parent", "--format=%P",
                           "HEAD", "--", ":(top,glob)**/*.lean"],
                          cwd=REPO, text=True, stdout=subprocess.PIPE)
    parents = last.stdout.split()
    if last.returncode or not parents:
        return set()
    return git_paths(parents[0]) or set()


def source_file(name: str) -> str:
    if not MODULE.fullmatch(name):
        raise ValueError(f"Invalid module name {name!r}")
    if name == verify.BAND:
        return (verify.BAND_DIR.relative_to("..") / verify.source_path(name)).as_posix()
    return "lean/" + verify.source_path(name).as_posix()


@dataclass
class Plan:
    graph: dict[str, set[str]]
    affected: set[str]
    kernel_tests: bool
    broad: bool
    limit: int

    def summary(self) -> str:
        deferred = sorted(self.affected - self.graph.keys())
        scope = "Conservative scope (new branch, missing base, lock or planner change)" if self.broad else "Diff scope"
        text = (f"### Focused Lean checks\n\n{scope}. Planned cold build of {len(self.graph)} "
                f"modules including imports (limit {self.limit}). "
                f"{len(deferred)} affected modules outside this build.\n\n")
        if self.graph:
            text += "Planned modules: " + ", ".join(sorted(self.graph)) + ".\n\n"
        if deferred:
            text += "Deferred: " + ", ".join(deferred[:20]) + (" …" if len(deferred) > 20 else "") + ".\n\n"
        return text + ("Source lint does not establish proof correctness. The full audit, including "
                       "statement contracts and kernel replay, requires manual dispatch with "
                       "full_audit enabled.\n")


def plan(graph, changed, recent=(), limit=LIMIT):
    """Take whole import closures only. Changed files precede downstream consumers."""
    order = tuple(TopologicalSorter(graph).static_order())
    paths = {n: source_file(n) for n in graph}
    broad = changed is None or bool((LOCKS | PLANNER).intersection(changed))
    changed = changed or set()
    direct = {n for n, path in paths.items() if path in changed}
    affected = set(graph) if broad else direct.copy()
    depth = broad or bool(DEPTH_INPUTS.intersection(changed))
    for n in order:
        if graph[n] & affected:
            affected.add(n)
    # A new table or test runs the exact depth fixture only. Only an actual
    # change to the module itself invalidates its hundreds of consumers.
    if depth and DEPTH in graph:
        affected.add(DEPTH)

    def closure(n):
        selected, todo = set(), [n]
        while todo and len(selected) <= limit:
            current = todo.pop()
            if current not in selected:
                selected.add(current)
                todo.extend(graph[current] - selected)
        return selected

    needed = {n: closure(n) for n in affected}
    included = set()
    recent_modules = {n for n in affected if paths[n] in recent}

    def priority(n):
        # In a broad scan, a short import chain may carry several edits together.
        # Rank feasible closures by the share of recent modules they cover.
        deps = needed[n]
        share = Fraction(len(deps & recent_modules), len(deps)) if broad and n in recent_modules else 0
        return (not (n == DEPTH and depth), n not in recent_modules, n not in direct,
                -share, len(deps), n)

    for n in sorted((n for n in affected if len(needed[n]) <= limit), key=priority):
        if len(included | needed[n]) <= limit:
            included.update(needed[n])
    kernel = broad or bool(CONTROLS & changed) or any(p.endswith(".lean") for p in changed)
    return Plan({n: graph[n] for n in order if n in included}, affected, kernel, broad, limit)


def compile_certificate(folder: Path, env):
    """Check all 105 probes in one Lean invocation without concurrent elaboration."""
    path = verify.source_path(COUNT_CERTIFICATE)
    obj = (folder / path).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    # Even with -j1, async elaboration retains work for later declarations.
    # The option only controls scheduling. All the original decide +kernel
    # calls and diagnostics are checked. Full release replay uses verify.py.
    cmd = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
           "-o", str(obj), str(path)]
    print(f"Compiling {COUNT_CERTIFICATE} with synchronous elaboration.", flush=True)
    start = monotonic()
    with ThreadPoolExecutor(max_workers=1) as pool:
        build = pool.submit(verify.run, cmd, env=env)
        while not wait([build], timeout=60).done:
            print(f"Still checking {COUNT_CERTIFICATE} after {monotonic() - start:.0f}s.", flush=True)
        diagnostics = build.result()
    if diagnostics or not obj.is_file():
        raise ValueError(f"{path}: missing object or unexpected output\n{diagnostics}")
    print(f"Checked {COUNT_CERTIFICATE} in {monotonic() - start:.0f}s.", flush=True)


def rebuild_selected(selected, folder: Path, env):
    """Build independent modules, the certificate alone, then its consumers."""
    if COUNT_CERTIFICATE not in selected:
        verify.rebuild(selected, folder, env, 2, report_root=None)
        return

    before, after = {}, {}
    for module in TopologicalSorter(selected).static_order():
        deps = selected[module]
        if module == COUNT_CERTIFICATE:
            continue
        if COUNT_CERTIFICATE in deps or deps & after.keys():
            # Only edges internal to this last stage still need scheduling.
            # All earlier imports remain available in the same fresh directory.
            after[module] = deps & after.keys()
        else:
            before[module] = deps
    if before:
        verify.rebuild(before, folder, env, 2, report_root=None)
    compile_certificate(folder, env)
    if after:
        verify.rebuild(after, folder, env, 2, report_root=None)


def compile_plan(selected, codes):
    """Never load project objects from the checkout, Lake cache or user environment."""
    imports = sorted({m for n in selected for m in re.findall(
        r"(?m)^\s*import\s+(Mathlib(?:\.\w+)+)\s*$", codes[n])})
    if imports:
        subprocess.run(["lake", "exe", "cache", "get", *imports], cwd=verify.ROOT, check=True)
    else:
        subprocess.run(["lake", "env", "true"], cwd=verify.ROOT, check=True)
    deps = verify.dependencies()
    with tempfile.TemporaryDirectory(prefix="lean-ci-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *deps]), LEAN_ABORT_ON_PANIC="1")
        rebuild_selected(selected, Path(tmp), env)
        if DEPTH in selected:
            subprocess.run(["python3", "-B", "-m", "unittest", "-v", "test_depth"],
                           env=env, cwd=verify.ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default=os.environ.get("CI_BASE", ""))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lint-only", action="store_true", help="only check source coverage and names")
    mode.add_argument("--compile", action="store_true", help="compile the bounded plan")
    mode.add_argument("--github", action="store_true", help="write step summary and boolean outputs")
    args = parser.parse_args()
    sources, graph, codes = verify.inventory(["FinalLayer", verify.BAND, "Paper", "Unconditional"])
    if not args.compile:
        lint(sources, codes)
    if args.lint_only:
        return
    chosen = plan(graph, git_paths(args.base), previous_paths())
    if args.compile:
        if chosen.graph:
            compile_plan(chosen.graph, codes)
        print(f"Compiled {len(chosen.graph)} project modules in a fresh directory.")
    else:
        summary = chosen.summary()
        print(summary)
        if len(chosen.affected - chosen.graph.keys()) > 20:
            print("All deferred modules:", " ".join(sorted(chosen.affected - chosen.graph.keys())))
        if args.github:
            with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a", encoding="utf8") as out:
                out.write(summary)
            with Path(os.environ["GITHUB_OUTPUT"]).open("a", encoding="utf8") as out:
                out.write(f"build={str(bool(chosen.graph)).lower()}\n")
                out.write(f"kernel={str(chosen.kernel_tests).lower()}\n")


if __name__ == "__main__":
    main()
