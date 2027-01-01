#!/usr/bin/env python3
"""Build or query an offline JSON Lines index of the complete arXiv map.

From lean/ with the current Paper objects already built:
  lake env python3 -B arxiv_full_review.py --jsonl review.jsonl
  python3 -B arxiv_full_review.py --index review.jsonl --line main:244
  python3 -B arxiv_full_review.py --index review.jsonl --proof aux:defect-pattern --compact
  python3 -B arxiv_full_review.py --index review.jsonl --theorem Paper.ReleaseEncoding.complete --expand-types
  python3 -B arxiv_full_review.py --index review.jsonl --definition Paper.ReleaseEncoding.Sampling
  python3 -B arxiv_full_review.py --index review.jsonl --file Paper/ArxivResults.lean --lean-line 35

Pass --arxiv-source ZIP_OR_DIRECTORY at export to match the pinned private
inputs. No TeX is copied. Queries use only Python and the saved snapshot.
All file paths are relative to lean/. Line ranges are one-based and inclusive.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess


SCHEMA = "arxiv-full-review-v2"
LEGACY = "arxiv-full-review-v1"
LIMITS = [
    "The map records human interpretations. Check the hypotheses and quantifier order in Lean.",
    "Types are pretty-printed from existing Lean objects. No rebuild or kernel replay is performed.",
    "Dependencies are direct project declarations with source ranges. Generated helpers and external "
    "dependencies can be absent. Use audit/Replay.lean for the logical dependency checks.",
    "Derived rows describe corrections. Empirical inputs and external results require separate evidence.",
    "Queries read a saved snapshot. Regenerate it after changing the map, proofs or built objects.",
    "The end checksum detects accidental corruption. Check provenance independently.",
]


def _definition_records(db, refs):
    """Reachable definitions only. Follow declaration types and definition bodies.

    Start with direct references in the mapped theorem types and proofs.
    The displayed graph has no edges through unlocated compiler helpers.
    """
    pending = list(refs)
    visited = set(refs)
    while pending:
        current = pending.pop()
        for part in db["lean"][current][5:7]:
            for i in part:
                name = db["symbols"][i]
                if name not in visited and db["lean"][name][3] in ("type", "def"):
                    visited.add(name)
                    pending.append(name)
    for name in sorted(visited - refs.keys()):
        mod, start, end, kind, _, base, body = db["lean"][name]
        path, lines = db["modules"][mod]
        if not 1 <= start <= end <= len(lines):
            raise ValueError(f"invalid definition location for {name}")
        text = "\n".join(lines[start-1:end])
        yield dict(record="definition", name=name, kind=kind, file=path, start=start, end=end,
                   lean=text, excerpt_sha256=sha256(text.encode()).hexdigest(),
                   definitions=sorted({db["symbols"][i] for i in base + body
                                       if db["symbols"][i] in visited and db["symbols"][i] not in refs}))


def review_records(source=None):
    """Read only the pinned source map and the built project. Fail on stale references."""
    import arxiv_full
    import arxiv_review
    import proof_browser
    import verify

    inputs = arxiv_full.read_inputs()
    rows = arxiv_full.validate(inputs, source)
    refs = arxiv_full.resolve(rows, verify.run, os.environ.copy())
    db = proof_browser.inspect(refs)
    definitions = list(_definition_records(db, refs))
    yield dict(
        record="manifest", schema=SCHEMA,
        map_sha256=sha256(inputs[arxiv_full.TABLE]).hexdigest(),
        source_files=arxiv_full.FILES, source_lengths=arxiv_full.LENGTHS,
        pinned_sha256=arxiv_full.DIGESTS,
        sections=[dict(source="SM", number=i, label=label, start=a)
                  for i, (a, label) in enumerate(arxiv_full.SECTIONS, 1)],
        demonstrations=[dict(source="SM", start=a, end=b, label=label, first=first, last=last)
                        for a, b, label, first, last in arxiv_full.PROOF_LINKS],
        export_checked=source is not None, limitations=LIMITS,
        status_counts=dict(Counter(r.status for r in rows)),
        range_count=len(rows), theorem_count=len(refs), definition_count=len(definitions),
        statements=[dict(source=s, start=a, end=b, kind=k, label=label, primary=proofs)
                    for s, a, b, k, label, proofs in arxiv_full.ENVIRONMENTS],
    )
    for row in rows:
        yield dict(record="range", **asdict(row))
    yield from definitions
    for entry in arxiv_review.records(rows, refs, db):
        # Many directly used definitions and lemmas have no separate manuscript
        # row. Give readers a place to continue even for these dependencies.
        links = {}
        for name in entry["type_dependencies"] + entry["other_proof_dependencies"]:
            mod, a, b, kind = db["lean"][name][:4]
            path, lines = db["modules"][mod]
            if not 1 <= a <= b <= len(lines):
                raise ValueError(f"invalid dependency location for {name}")
            links[name] = dict(file=path, start=a, end=b, kind=kind)
        yield dict(record="theorem", dependency_sources=links, **entry)


def _encode(obj):
    return (json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def write_index(path: Path, records) -> dict:
    """Validate and serialize before opening the destination. Never overwrite an index."""
    if path.suffix.lower() != ".jsonl" or path.exists() or path.is_symlink():
        raise ValueError("choose a new .jsonl path")
    it = iter(records)
    meta = next(it, None)
    if not isinstance(meta, dict) or meta.get("record") != "manifest":
        raise ValueError("missing review manifest")
    data = bytearray(_encode(meta))
    for entry in it:
        data.extend(_encode(entry))
    # Include the manifest in the checksum. This detects truncation or corruption,
    # and makes no assertion about who generated an index.
    data.extend(_encode(dict(record="end", sha256=sha256(data).hexdigest())))
    with path.open("xb") as out:
        out.write(data)
    return meta


def read_index(path: Path):
    """Check serialized bytes before returning possibly incomplete search results."""
    with path.open("rb") as stream:
        raw = stream.readline()
        meta = json.loads(raw)
        if not isinstance(meta, dict) or meta.get("record") != "manifest" or meta.get("schema") not in (LEGACY, SCHEMA):
            raise ValueError("unknown review format")
        digest = sha256(raw)
        ranges, proofs, definitions = [], {}, {}
        for raw in stream:
            entry = json.loads(raw)
            if not isinstance(entry, dict) or "record" not in entry:
                raise ValueError("malformed review record")
            if entry["record"] == "end":
                if entry["sha256"] != digest.hexdigest() or stream.read(1):
                    raise ValueError("review checksum mismatch or trailing data")
                break
            digest.update(raw)
            if entry["record"] == "range":
                ranges.append(entry)
            elif entry["record"] in ("theorem", "definition"):
                if entry["name"] in definitions or entry["name"] in proofs:
                    raise ValueError("duplicate declaration in review")
                if (not isinstance(entry["lean"], str)
                        or sha256(entry["lean"].encode()).hexdigest() != entry["excerpt_sha256"]):
                    raise ValueError("inconsistent Lean excerpt")
                if entry["record"] == "definition":
                    definitions[entry["name"]] = entry
                else:
                    proofs[entry["name"]] = entry
            else:
                raise ValueError("unexpected or duplicate review record")
        else:
            raise ValueError("incomplete review file")
    if (len(ranges) != meta["range_count"] or len(proofs) != meta["theorem_count"]
            or Counter(r["status"] for r in ranges) != meta["status_counts"]
            or any(n not in proofs for s in meta["statements"] for n in s["primary"])
            or {n for r in ranges for n in r["names"]} != proofs.keys()):
        raise ValueError("inconsistent theorem or range inventory")
    if meta["schema"] == SCHEMA:
        if (len(definitions) != meta.get("definition_count") or
                any(d["kind"] not in ("def", "type") or not set(d["definitions"]) <= definitions.keys()
                    for d in definitions.values())):
            raise ValueError("inconsistent definition inventory")
        for theorem in proofs.values():
            for name, link in theorem["dependency_sources"].items():
                if link["kind"] in ("def", "type"):
                    if name not in definitions or any(definitions[name][k] != link[k]
                                                      for k in ("file", "start", "end", "kind")):
                        raise ValueError("inconsistent definition location")
    elif definitions:
        raise ValueError("unexpected definitions in a v1 index")
    # Older v1 exports only stored coordinates. Their line and theorem queries
    # still work, but --proof requires an explicit statement-to-proof link.
    for block in meta["demonstrations"]:
        if "label" not in block:
            continue
        parent = [s for s in meta["statements"] if s["label"] == block["label"]]
        if (len(parent) != 1 or parent[0]["source"] != block["source"]
                or not parent[0]["end"] < block["start"] < block["end"]
                or not {block["first"], block["last"]} <= proofs.keys()):
            raise ValueError("invalid statement-to-proof link")
    return dict(meta, definitions=definitions), ranges, proofs


def query(index, *, line=None, theorem=None, file=None, lean_line=None, label=None, proof=None,
          definition=None, expand_types=False, compact=False):
    """Return all linked material for a range or the exact theorem(s) requested."""
    meta, rows, proofs = index
    manifest = {k: v for k, v in meta.items() if k not in ("statements", "definitions")}
    definitions = meta.get("definitions", {})
    if sum(x is not None for x in (line, theorem, file, label, proof, definition)) != 1:
        raise ValueError("select one manuscript line, label, proof, theorem, definition or Lean file")
    if lean_line is not None and (file is None or lean_line < 1):
        raise ValueError("--lean-line requires --file and a positive line number")
    if definition is not None or expand_types:
        if meta["schema"] == LEGACY:
            raise ValueError("definition queries require a v2 export")
        if compact:
            raise ValueError("omit --compact to display definition sources")
    if definition is not None:
        if definition not in definitions:
            raise ValueError("no matching definition in this review")
        entry = definitions[definition]
        edges = [definitions[n] for n in entry["definitions"]] if expand_types else []
        return dict(manifest=manifest, definitions=[entry, *edges])
    if proof is not None:
        linked = [d for d in meta["demonstrations"] if d.get("label") == proof]
        if len(linked) != 1:
            raise ValueError("the index has no unique explicit proof for this label")
        label = proof
    if line is not None or label is not None:
        if line is not None:
            match = re.fullmatch(r"(main|SM):([1-9]\d*)", line)
            if not match:
                raise ValueError("use --line main:244 or --line SM:124")
            source, start, end = match[1], int(match[2]), int(match[2])
        else:
            matches = [t for t in meta["statements"] if label and t["label"] == label]
            if len(matches) != 1:
                raise ValueError("unknown or ambiguous manuscript label")
            source, start, end = (matches[0][k] for k in ("source", "start", "end"))
        spans = [(start, end)]
        if proof is not None:
            spans.append((linked[0]["start"], linked[0]["end"]))
        hits = [r for r in rows if r["source"] == source and any(
            r["start"] <= last and first <= r["end"] for first, last in spans)]
        selected = {n for r in hits for n in r["names"]}
        # A printed statement can span several rows. Keep its primary results
        # reachable even if the requested line only cites an intermediate fact.
        selected.update(n for s in meta["statements"] if s["source"] == source
                        and s["start"] <= end and start <= s["end"] for n in s["primary"])
    else:
        if file is not None:
            path = file.removeprefix("lean/")
            selected = {n for n, p in proofs.items() if p["file"] == path
                        and (lean_line is None or p["start"] <= lean_line <= p["end"])}
        else:
            selected = {theorem} if theorem in proofs else set()
        hits = [r for r in rows if selected.intersection(r["names"])]
    if not hits:
        raise ValueError("no matching entry in this review")
    statements = [s for s in meta["statements"] if any(
        r["source"] == s["source"] and r["start"] <= s["end"] and s["start"] <= r["end"] for r in hits)]
    entries = [proofs[n] for n in sorted(selected)]
    if compact:
        entries = [{k: p[k] for k in ("name", "file", "start", "end", "type")} for p in entries]
    answer = dict(manifest=manifest, statements=statements, ranges=hits, theorems=entries)
    if expand_types:
        names = {n for p in entries for n in p["type_dependencies"] if n in definitions}
        answer["definitions"] = [definitions[n] for n in sorted(names)]
    return answer


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--jsonl", type=Path, help="export to a new .jsonl file")
    mode.add_argument("--index", type=Path, help="query a previously exported .jsonl file")
    parser.add_argument("--arxiv-source", type=Path, help="Overleaf zip or directory to check at export")
    match = parser.add_mutually_exclusive_group()
    match.add_argument("--line", help="one manuscript line, e.g. main:244 or SM:124")
    match.add_argument("--label", help="exact statement label, e.g. thm:main2")
    match.add_argument("--proof", help="statement and linked explicit proof, e.g. aux:defect-pattern")
    match.add_argument("--theorem", help="fully qualified Lean theorem name")
    match.add_argument("--definition", help="exact project definition or type name")
    parser.add_argument("--expand-types", action="store_true",
                        help="include one level of project definitions from the type or selected definition")
    match.add_argument("--file", help="Lean source file relative to lean/")
    parser.add_argument("--compact", action="store_true", help="show theorem names, positions and types only")
    parser.add_argument("--lean-line", type=int, help="restrict --file to declarations spanning this line")
    args = parser.parse_args(argv)
    selectors = {k: getattr(args, k) for k in ("line", "label", "proof", "theorem", "file", "lean_line", "definition")}
    try:
        if args.jsonl:
            if args.compact or args.expand_types or any(v is not None for v in selectors.values()):
                parser.error("use --index for queries")
            meta = write_index(args.jsonl, review_records(args.arxiv_source))
            mode_text = "pinned source matched" if meta["export_checked"] else "map only, source not supplied"
            print(f"Saved {meta['range_count']} ranges, {meta['theorem_count']} theorems and "
                  f"{meta['definition_count']} definitions "
                  f"to {args.jsonl} ({mode_text}).")
        else:
            if args.arxiv_source:
                parser.error("--arxiv-source applies only to --jsonl export")
            result = query(read_index(args.index), compact=args.compact, expand_types=args.expand_types, **selectors)
            print(json.dumps(result, ensure_ascii=False, indent=2))
    except (ValueError, OSError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
