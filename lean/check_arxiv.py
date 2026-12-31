#!/usr/bin/env python3
"""Review the 29 December arXiv snapshot for the fixed-order seeded sampler.

For the 30 December manuscript use arxiv_full.py. Run verify_paper.py for
the merged libraries' type checking and kernel replay.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

from verify import ROOT, fingerprint, inspect_source, source_path
from verify_paper import HEADLINE_THEOREMS

INDEX = ROOT / "audit" / "arxiv.json"
HISTORICAL_COMMIT = "ee08158daed050e5009f8c280eb958248c98f0fe"
HISTORICAL_LOG_SHA256 = "fd0856c1b7564b2f348d8a2e66d34954471612284516dac400a5596e8e575a42"
# Relative paths and original file bytes under FinalLayer/, Paper/ and
# Unconditional/ at ee08158. The three root import lists are excluded.
HISTORICAL_MODULES_SHA256 = "11287e436c120cb5bd87178ea45ba22c0b350a87395c7d24fc63c1d58f5f256c"
SHARED = ("FixedInterfaces", "HaarMeasure", "VacuityAudit")
# Some Lean namespaces span more than one source module.
DECLARATION_MODULE = {
    "Paper.Seeded.ColumnDP.execute_ops": "Paper.Seeded.ColumnDPCost",
    "Paper.Seeded.ColumnDP.execute_peak": "Paper.Seeded.ColumnDPCost",
    "Paper.Seeded.ColumnPrecision.mass_error": "Paper.Seeded.ColumnPrecisionRule",
    "Paper.Seeded.ColumnPrecision.rule_accuracy": "Paper.Seeded.ColumnPrecisionRule",
}
SCOPES = {"proved", "partial", "model", "review", "open"}
SPECIAL = {"sm:bands": r"{sm:bands}", "sm:cost": r"{sm:cost}",
           "paired-parity": r"\textit{Beyond tensor products.}"}
ENVIRONMENT = re.compile(
    r"\\begin\{(?:theorem|lemma|auxlemma|definition|proposition|corollary)\}"
    r"(?:\[[^\]]*\])?\s*\\label\{([^}]+)\}"
)


def check_zip(index, filename):
    documents = {}
    with zipfile.ZipFile(filename) as archive:
        for name, digest in index["sha256"].items():
            if archive.namelist().count(name) != 1:
                raise ValueError(f"Expected one copy of {name}")
            data = archive.read(name)
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Manuscript changed: {name}. Review affected claims.")
            if name.endswith(".tex"):
                documents[name] = data.decode("utf-8").splitlines()
    for name, lines in documents.items():
        # Both pinned documents put the label immediately after the opening
        # environment, with one optional title and possibly a line break.
        labels = ENVIRONMENT.findall("\n".join(line for line in lines
                                               if not line.lstrip().startswith("%")))
        for label in labels:
            if index["claims"].get(label, {}).get("source") != name:
                raise ValueError(f"Unindexed environment in {name}: {label}")
    for label, row in index["claims"].items():
        lines = documents[row["source"]]
        marker = SPECIAL.get(label, r"\label{" + label + "}")
        if not 1 <= row["line"] <= len(lines) or marker not in lines[row["line"] - 1]:
            raise ValueError(f"Wrong version or location for {label}")


def validate(index):
    if index["schema"] != 1 or not index["claims"]:
        raise ValueError("Missing or unsupported index")
    if index.get("proof_commit") != HISTORICAL_COMMIT:
        raise ValueError("This index must reference the historical seeded sampler at ee08158")
    for name, digest in index["sha256"].items():
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid SHA256 for {name}")
    positions = {}
    for label, row in index["claims"].items():
        if (row["scope"] not in SCOPES or not row["what"] or
                row["source"] not in index["sha256"] or row["line"] < 1):
            raise ValueError(f"Incomplete review for {label}")
        if row["scope"] in {"partial", "model"} and not row["checked"]:
            raise ValueError(f"Missing checked entry point for {label}")
        if row["scope"] == "proved" and (not row["checked"] or row["remaining"]):
            raise ValueError(f"Inconsistent proof status for {label}")
        if row["scope"] != "proved" and not row["remaining"]:
            raise ValueError(f"Missing scope boundary for {label}")
        for name in row["checked"]:
            if name not in HEADLINE_THEOREMS:
                raise ValueError(f"{label} refers to an unregistered theorem {name}")
            if not name.startswith("Paper.Seeded."):
                raise ValueError(f"{label} refers to another proof instead of the seeded sampler")
            if name in positions:
                continue
            module, short = name.rsplit(".", 1)
            module = DECLARATION_MODULE.get(name, module)
            path = source_path(module)
            code, _ = inspect_source(module, (ROOT / path).read_text(encoding="utf-8"))
            if not re.search(r"^namespace " + re.escape(name.rsplit(".", 1)[0]) + r"\s*$", code, re.M):
                raise ValueError(f"Missing namespace for {name} in {path}")
            matches = list(re.finditer(r"^theorem " + re.escape(short) + r"(?=\s)", code, re.M))
            if len(matches) != 1:
                raise ValueError(f"Missing or ambiguous declaration {name} in {path}")
            positions[name] = f"{path}:{1 + code.count(chr(10), 0, matches[0].start())}"
    return positions


def historical_modules(root):
    """Reconstruct the 205 original library files for the archived report only."""
    modules = {str(f.relative_to(root)): f.read_bytes()
               for lib in ("FinalLayer", "Unconditional") for f in (root / lib).rglob("*.lean")}
    for name in SHARED:
        path = f"Paper/{name}.lean"
        modules[path] = (root / path).read_bytes()
    seeded = root / "Paper" / "Seeded"
    for f in seeded.rglob("*.lean"):
        path = f"Paper/{f.relative_to(seeded).as_posix()}"
        if path in modules:
            raise ValueError(f"Duplicate historical module {path}")
        data = f.read_bytes().replace(b"Paper.Seeded.", b"Paper.")
        if path == "Paper/SwapScheduleConcrete.lean":
            # The migrated proof avoids generating a second FinalLayer.grow.eq_def.
            # Reverse exactly this tactic edit before comparing the historical hash.
            migrated = b"    simp only [grow, newSite]\n    linarith [ih S, ih (insert x S)]"
            original = b"    unfold grow newSite\n    linarith [ih S, ih (insert x S)]"
            if data.count(migrated) != 1:
                raise ValueError("Unexpected change to the migrated grow_mono proof")
            data = data.replace(migrated, original)
        modules[path] = data
    return modules


def check_log(filename=None):
    """Check the pinned historical report and its module sources, never the current build."""
    if filename is None:
        result = subprocess.run(
            ["git", "--no-lazy-fetch", "show", f"{HISTORICAL_COMMIT}:lean/paper_verification.txt"],
            cwd=ROOT, capture_output=True,
        )
        if result.returncode:
            raise ValueError("Historical log unavailable. Supply --check-log PATH with the ee08158 report.")
        data = result.stdout
    else:
        data = filename.read_bytes()
    if hashlib.sha256(data).hexdigest() != HISTORICAL_LOG_SHA256:
        raise ValueError("Stale or mismatched historical verification record. Expected the ee08158 report.")
    if fingerprint(historical_modules(ROOT)) != HISTORICAL_MODULES_SHA256:
        raise ValueError("Stale historical record. The seeded or shared module sources have changed.")


def trace(names, positions):
    """Read kernel declaration references from a Lake build, without editing the sources."""
    if not names:
        return []
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "audit/Trace.lean", *names],
        cwd=ROOT, capture_output=True, text=True,
    )
    if proc.returncode or proc.stderr:
        raise ValueError(f"Build the Lean libraries before tracing. {proc.stderr or proc.stdout[-800:]}")
    records = [json.loads(line) for line in proc.stdout.splitlines()]
    if [r["name"] for r in records] != list(names):
        raise ValueError("Unexpected declaration list")
    for r in records:
        location = f"{source_path(r['module'])}:{r['start']}"
        if r["name"] in positions:
            if not r["is_theorem"]:
                raise ValueError(f"Expected a theorem for {r['name']}")
            if location != positions[r["name"]]:
                raise ValueError(f"Rebuild before tracing. Source location mismatch for {r['name']}")
        r["location"] = location
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, help="local Overleaf source export, read without extraction")
    parser.add_argument("--claim", help="print one claim and its checked declarations as JSON")
    parser.add_argument("--check-log", nargs="?", const=True, type=Path, metavar="PATH",
                        help="check the ee08158 log from local Git or an exported file and its original modules")
    parser.add_argument("--trace", action="store_true",
                        help="include declaration types and direct project references from a Lake build")
    parser.add_argument("--require-full", action="store_true",
                        help="exit 2 if any indexed scope has remaining work")
    args = parser.parse_args()
    index = json.loads(INDEX.read_text(encoding="utf-8"))
    positions = validate(index)
    claims = index["claims"]
    if args.zip:
        check_zip(index, args.zip)
    if args.check_log:
        check_log(None if args.check_log is True else args.check_log)
    report = {"edition": index["edition"], "proof_commit": HISTORICAL_COMMIT,
              "scope_note": index["scope"], "zip_verified": bool(args.zip),
              "historical_log_checked": bool(args.check_log)}
    if args.claim:
        if args.claim not in claims:
            raise ValueError(f"Unknown claim: {args.claim}")
        report.update(label=args.claim, **claims[args.claim])
        report["locations"] = {n: positions[n] for n in report["checked"]}
    else:
        report["scopes"] = Counter(c["scope"] for c in claims.values())
        report["indexed_theorems"] = len(positions)
    if args.trace:
        report["sha256"] = index["sha256"]
        if not args.claim:
            report["claims"] = claims
        selected = [claims[args.claim]] if args.claim else list(claims.values())
        checked = report.get("checked", list(positions))
        related = list(dict.fromkeys(n for row in selected for n in row.get("related_only", [])))
        names = list(dict.fromkeys(checked + related))
        records = {r["name"]: r for r in trace(names, positions)}
        report["declarations"] = [records[n] for n in checked]
        report["related_declarations"] = [records[n] for n in related]
    print(json.dumps(report, ensure_ascii=False, indent=2))
    if args.require_full and any(c["scope"] != "proved" for c in claims.values()):
        print("The historical seeded-sampler index still contains open obligations.", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (KeyError, OSError, ValueError, zipfile.BadZipFile) as error:
        sys.exit(f"Index check failed: {error}")
