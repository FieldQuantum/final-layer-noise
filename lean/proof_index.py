#!/usr/bin/env python3
"""Build the offline arXiv browser for a committed set of Lean sources.

Use the two indexes generated from the same freshly built project.
  python3 -B proof_index.py --review review.jsonl --paths paths.jsonl.gz \
      --output /tmp/ProofIndex.html

The output embeds the mapped Lean snippets, never the Overleaf source.
The SHA in links is a proof commit. Publishing the HTML itself can be
done in a subsequent commit. Pin --revision for an exact reconstruction.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

import arxiv_full
import arxiv_full_review as review
import proof_paths
import verify
import verify_paper


ROOT = Path(__file__).resolve().parent
TEMPLATE = ROOT / "audit" / "ProofIndex.template.html"


def git_revision(revision):
    if revision is not None and not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("expected a full commit ID")
    sha = subprocess.check_output(["git", "rev-parse", "--verify", (revision or "HEAD") + "^{commit}"],
                                  cwd=ROOT, text=True).strip()
    if not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError("unexpected Git revision")
    inputs = ["Paper", "Paper.lean", "Unconditional", "Unconditional.lean", "FinalLayer", "FinalLayer.lean",
              verify.BAND_DIR.as_posix(), "ARXIV.md", arxiv_full.TABLE, "arxiv_full.py", "arxiv_s3.py",
              "verify_paper.py", "proof_paths.py", "proof_index.py", "audit/ProofIndex.template.html"]
    subprocess.run(["git", "diff", "--exit-code", "--quiet", sha, "--", *inputs], check=True, cwd=ROOT)
    if subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard", "--", *inputs], cwd=ROOT):
        raise ValueError("uncommitted index inputs")
    return sha


def titles(text):
    """Reuse the visible Chinese titles in the 23-statement table."""
    result = {}
    for line in text.splitlines():
        m = re.match(r"^\| (?:main|SM) [0-9]+–[0-9]+ \| ([^|]+) \| `([^`]+)` \| ", line)
        if m:
            if m[2] in result:
                raise ValueError("duplicate label " + m[2])
            result[m[2]] = m[1]
    return result


def content(index, trace, sha):
    meta, rows, proofs = index
    header, graph = trace
    if (meta["schema"] != review.SCHEMA or meta["pinned_sha256"] != arxiv_full.DIGESTS or
            meta["map_sha256"] != sha256((ROOT / arxiv_full.TABLE).read_bytes()).hexdigest()):
        raise ValueError("stale arXiv index")
    if header["checks"] != {n: list(v) for n, v in verify_paper.PATHS.items()}:
        raise ValueError("stale dependency checks")
    sources = verify.inventory(["FinalLayer", verify.BAND, "Paper", "Unconditional"])[0]
    if verify.fingerprint(sources) != header["source_sha256"] or set(sources) != set(header["modules"]):
        raise ValueError("the graph is for a different source tree")
    files = {}
    for m, source in sources.items():
        f = (verify.BAND_DIR if m == verify.BAND else Path()) / verify.source_path(m)
        if header["modules"][m] != f.as_posix():
            raise ValueError("unexpected source file " + m)
        files[f.as_posix()] = source.decode().splitlines()

    def excerpt(name, data):
        if name not in graph:
            raise ValueError("unknown declaration " + name)
        module, _, line = graph[name][:3]
        path, a, b = data["file"], data["start"], data["end"]
        if (path != header["modules"][module] or not 1 <= a <= b <= len(files[path]) or
                (line is not None and not a <= line <= b)):
            raise ValueError("location mismatch for " + name)
        part = "\n".join(files[path][a-1:b])
        if data.get("lean", part) != part:
            raise ValueError("stale excerpt for " + name)
        return part

    zh = titles((ROOT / "ARXIV.md").read_text(encoding="utf-8"))
    if set(zh) != {s["label"] for s in meta["statements"]}:
        raise ValueError("statement labels disagree with the guide")
    statements = [dict(s, zh=zh[s["label"]]) for s in meta["statements"]]
    defs = {}
    for name, d in meta["definitions"].items():
        excerpt(name, d)
        defs[name] = {k: d[k] for k in ("kind", "file", "start", "end", "definitions", "lean")}
    exported = {}
    for name, entry in proofs.items():
        excerpt(name, entry)
        _, kind, _, decl, body, _ = graph[name]
        if (kind != "theorem" or set(entry["type_dependencies"]) - set(decl)
                or set(entry["other_proof_dependencies"]) - set(body)):
            raise ValueError("graph mismatch for " + name)
        exported[name] = {k: v for k, v in entry.items() if k not in ("dependency_sources", "excerpt_sha256")}
        for n, record in entry["dependency_sources"].items():
            if n not in proofs and n not in defs:
                defs[n] = dict(record, lean=excerpt(n, record))

    available = set(proofs) | set(defs)
    for entry in (*exported.values(), *defs.values()):
        for key in ("type_dependencies", "other_proof_dependencies", "definitions"):
            if set(entry.get(key, ())) - available:
                raise ValueError("missing linked declaration")
    routes = {}
    for path in proof_paths.checked_routes(header, graph):
        routes.setdefault(path[0]["name"], []).append(path)
    return dict(rows=rows, proofs=exported, defs=defs, statements=statements,
                sections=meta["sections"], demonstrations=meta["demonstrations"],
                revision=sha, digest=meta["map_sha256"], routes=dict(sorted(routes.items())))


def render(template, data, meta):
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    payload = raw.replace("<", r"\u003c").replace(">", r"\u003e").replace("&", r"\u0026")
    values = dict(DATA=payload, REVISION=data["revision"], SHORT=data["revision"][:7],
                  RANGES=len(data["rows"]), PROOFS=len(data["demonstrations"]),
                  STATEMENTS=len(data["statements"]), THEOREMS=len(data["proofs"]),
                  DEFINITIONS=meta["definition_count"], ROOTS=len(data["routes"]),
                  ROUTES=sum(map(len, data["routes"].values())), DERIVED=meta["status_counts"]["derived"],
                  MAIN=meta["source_lengths"]["main"], SM=meta["source_lengths"]["SM"],
                  EXPORT="已核对导出文件。" if meta["export_checked"] else "本次仅核对索引。")
    tokens = re.findall(r"@@([A-Z]+)@@", template)
    if tokens.count("DATA") != 1 or set(tokens) != values.keys():
        raise ValueError("template fields do not match the renderer")
    return re.sub(r"@@([A-Z]+)@@", lambda m: f"{values[m[1]]:,}" if isinstance(values[m[1]], int)
                  else values[m[1]], template)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--review", type=Path, required=True)
    parser.add_argument("--paths", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--revision", help="40-digit proof commit ID, defaults to HEAD")
    args = parser.parse_args(argv)
    try:
        sha = git_revision(args.revision)
        index = review.read_index(args.review)
        trace = proof_paths.read_index(args.paths)
        data = content(index, trace, sha)
        html = render(TEMPLATE.read_text(encoding="utf-8"), data, index[0])
        with args.output.open("x", encoding="utf-8") as f:
            f.write(html)
        print(f'Wrote {args.output} for {sha} with {len(data["proofs"])} mapped theorems.')
        return 0
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as err:
        print(f"Cannot build proof index: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
