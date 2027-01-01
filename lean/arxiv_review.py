#!/usr/bin/env python3
"""Export a JSON Lines review file for arXiv S3 using the built Lean environment.

Each theorem occurs once. Types come from Lean. Direct references are
restricted to project declarations with source ranges. This view is for
navigation only. Run verify_paper.py for exhaustive dependency checks.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path

import arxiv_s3
import proof_browser
import verify


def records(rows, refs, db):
    uses = defaultdict(list)
    for row in rows:
        for name in row.names:
            uses[name].append(dict(source=row.source, start=row.start, end=row.end,
                                   status=row.status, title=row.title))
    if uses.keys() != refs.keys():
        raise ValueError("inconsistent set of theorem names")
    symbols = db["symbols"]
    for name in sorted(refs):
        mod, a, b, kind, signature, base, proof = db["lean"][name]
        path, lines = db["modules"][mod]
        if kind != "thm" or not signature or [mod, a, b] != refs[name] or not 1 <= a <= b <= len(lines):
            raise ValueError(f"invalid Lean record for {name}")
        text = "\n".join(lines[a-1:b])
        yield dict(name=name, references=uses[name], file=path, start=a, end=b,
                   type=signature, lean=text, excerpt_sha256=sha256(text.encode()).hexdigest(),
                   type_dependencies=[symbols[i] for i in base],
                   other_proof_dependencies=[symbols[i] for i in proof])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arxiv-source", type=Path, help="check an Overleaf zip or directory")
    parser.add_argument("--jsonl", type=Path, required=True, help="new .jsonl file")
    args = parser.parse_args()
    if args.jsonl.suffix.lower() != ".jsonl" or args.jsonl.exists():
        parser.error("use a new .jsonl path")
    rows = arxiv_s3.validate(arxiv_s3.read_inputs(), args.arxiv_source)
    refs = arxiv_s3.resolve(rows, verify.run, os.environ.copy())
    db = proof_browser.inspect(refs)
    entries = list(records(rows, refs, db))
    with args.jsonl.open("x", encoding="utf-8") as out:
        for entry in entries:
            print(json.dumps(entry, ensure_ascii=False, separators=(",", ":")), file=out)
    print(arxiv_s3.summary(rows, refs, args.arxiv_source))
    print(f"Exported {len(entries)} records to {args.jsonl}")


if __name__ == "__main__":
    main()
