#!/usr/bin/env python3
"""Validate the arXiv index or print the review entry for a manuscript label.

This checks version and declaration links. Lean type checking and kernel replay
are performed by verify_paper.py. Neither command decides TeX equivalence.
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

from verify import ROOT, controls, fingerprint, inspect_source, inventory, source_path
from verify_paper import HEADLINE_THEOREMS

INDEX = ROOT / "audit" / "arxiv.json"
# Some Lean namespaces span more than one source module.
DECLARATION_MODULE = {
    "Paper.ColumnDP.execute_ops": "Paper.ColumnDPCost",
    "Paper.ColumnDP.execute_peak": "Paper.ColumnDPCost",
    "Paper.ColumnPrecision.mass_error": "Paper.ColumnPrecisionRule",
    "Paper.ColumnPrecision.rule_accuracy": "Paper.ColumnPrecisionRule",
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
            if name in positions:
                continue
            module, short = name.rsplit(".", 1)
            module = DECLARATION_MODULE.get(name, module)
            path = source_path(module)
            code, _ = inspect_source(module, (ROOT / path).read_text(encoding="utf-8"))
            matches = list(re.finditer(r"^theorem " + re.escape(short) + r"(?=\s)", code, re.M))
            if len(matches) != 1:
                raise ValueError(f"Missing or ambiguous declaration {name} in {path}")
            positions[name] = f"{path}:{1 + code.count(chr(10), 0, matches[0].start())}"
    return positions


def check_log(filename):
    """Detect stale recorded inputs. This does not run Lean or authenticate the log."""
    lines = filename.read_text(encoding="utf-8").splitlines()
    files, _, _ = inventory(["FinalLayer", "Paper", "Unconditional"])
    expected = [
        f"Scanned {len(files)} files. Lean source SHA256 {fingerprint(files)}",
        f"Verifier and environment SHA256 {fingerprint(controls(True))}",
        f"Paper + Unconditional named regression checks: {len(HEADLINE_THEOREMS)}",
    ]
    for line in expected:
        if lines.count(line) != 1:
            raise ValueError(f"Stale or missing verification record. Expected {line}")
    if (not lines or lines[-1] != "Verified FinalLayer + Paper + Unconditional in an empty project output directory."
            or len(lines) < 2 or not re.fullmatch(r"Kernel replay passed for [1-9]\d* constants", lines[-2])):
        raise ValueError("Incomplete joint verification record")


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
        if r["name"] in positions and location != positions[r["name"]]:
            raise ValueError(f"Rebuild before tracing. Source location mismatch for {r['name']}")
        r["location"] = location
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, help="local Overleaf source export, read without extraction")
    parser.add_argument("--claim", help="print one claim and its checked declarations as JSON")
    parser.add_argument("--check-log", action="store_true",
                        help="compare source and verifier hashes with paper_verification.txt")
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
        check_log(ROOT / "paper_verification.txt")
    report = {"edition": index["edition"], "zip_verified": bool(args.zip),
              "log_inputs_checked": args.check_log}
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
        report["scope_note"] = index["scope"]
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
        print("The arXiv index still contains open obligations.", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (KeyError, OSError, ValueError, zipfile.BadZipFile) as error:
        sys.exit(f"Index check failed: {error}")
