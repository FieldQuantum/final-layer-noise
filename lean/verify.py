"""Recheck project sources in an empty output directory with Lake's dependencies.

Run with 'lake env python3 verify.py' after installing the pinned packages.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    env = dict(os.environ)
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(f"Expected Lean 4.19.0, got {version}")
    print(version, flush=True)
    entry = (ROOT / "FinalLayer.lean").read_text(encoding="utf-8")
    modules = re.findall(r"^import (FinalLayer\.\w+)$", entry, re.M)
    files = [Path(*m.split(".")).with_suffix(".lean") for m in modules]
    sources = {p.relative_to(ROOT) for p in (ROOT / "FinalLayer").rglob("*.lean")}
    if set(files) != sources or len(files) != len(sources):
        raise SystemExit("Check the module list in FinalLayer.lean")
    names = []
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder)
        (out / "FinalLayer").mkdir()
        # Do not read local project objects left over from an earlier build.
        project = (ROOT / ".lake" / "build" / "lib" / "lean").resolve()
        deps = [p for p in env["LEAN_PATH"].split(os.pathsep) if p and Path(p).resolve() != project]
        env["LEAN_PATH"] = os.pathsep.join([folder, *deps])
        for source in [*files, Path("FinalLayer.lean")]:
            code = (ROOT / source).read_text(encoding="utf-8")
            if re.search(r"^\s*(axiom|unsafe|opaque|constant)\b|\bsorry\b|\badmit\b", code, re.M):
                raise SystemExit(f"Unexpected declaration or placeholder in {source}")
            names.extend(re.findall(r"^theorem (\S+)", code, re.M))
            obj = (out / source).with_suffix(".olean")
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "-o", str(obj), str(source)],
                cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(result.stdout)
            print(f"{source} checked", flush=True)
        audit = result.stdout
    items = re.findall(
        r"^'FinalLayer\.(\w+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$",
        audit, re.M,
    )
    if [name for name, _ in items] != names or len(names) != len(set(names)):
        raise SystemExit("The theorem list and the axiom audit differ")
    for name, deps in items:
        extra = {x.strip() for x in deps.split(",") if x.strip()} - STANDARD
        if extra:
            raise SystemExit(f"{name} has additional axiom dependencies: {sorted(extra)}")
    print(audit, end="")
    print(f"{len(names)} public theorems checked.")


if __name__ == "__main__":
    main()
