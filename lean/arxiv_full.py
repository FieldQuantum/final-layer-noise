#!/usr/bin/env python3
"""Check the full arXiv source map, optionally matching an Overleaf export.

The line map is a human review. These checks enforce coverage, statement
anchors and Lean declaration locations. They do not prove equivalence of a
natural-language claim and its Lean type or certify experimental records.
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

import arxiv_s3
import manuscript

ROOT = Path(__file__).resolve().parent
TABLE = "audit/ArxivFull.tsv"
TABLE_SHA256 = "54b78f3b7775ab57e1a7a673fdf6d16ff5f77a86de38a236fc9f23039586103a"
FILES = arxiv_s3.FILES
DIGESTS = arxiv_s3.DIGESTS
LENGTHS = arxiv_s3.LENGTHS
SCOPE = tuple((src, 1, length) for src, length in LENGTHS.items())

# The coordinates and names are independent of the full map. Reuse the
# reviewed S3 anchors for the eleven local, joint and planar lemmas.
ENVIRONMENTS = (
    ("main", 228, 230, "theorem", "thm:main", ("Paper.NewBasic.theorem_one", "Paper.ArxivResults.complete",
      "CoreReview.main_results")),
    ("main", 237, 239, "theorem", "thm:main2",
     ("Paper.NewSampler.fixed", "Paper.NewSampler.fixed_direct", "Paper.NewLogScale.uniform_sufficient_iff",
      "Paper.UniformAccuracy.theorem_two", "Paper.ArxivResults.complete", "CoreReview.main_results")),
    ("main", 321, 323, "corollary", "cor:fixed", ("Paper.NewFixed.confidence",)),
    ("main", 335, 337, "corollary", "cor:readout", ("Paper.NewChannel.corollary",)),
    ("main", 345, 347, "corollary", "cor:diagonal", ("Paper.NewObservable.joint",)),
    ("SM", 123, 136, "theorem", "sm:thm:retained",
     ("Paper.NewBounds.joint", "Paper.NewBounds.shared", "Paper.NewBasic.theorem_one",
      "Paper.NewSampler.uniform", "Paper.ArxivResults.complete", "CoreReview.both_bounds")),
    *(("SM", a, b, "auxlemma" if label.startswith("aux:") else "lemma", label, (proof,))
      for a, b, label, proof in arxiv_s3.LEMMAS),
    ("SM", 1540, 1549, "lemma", "sm:one-loss", ("Paper.RoutePrior.uniform_product_loss",
      "CoreReview.single_qubit")),
    ("SM", 1826, 1833, "theorem", "sm:thm:channel", ("Paper.NewChannel.readout",)),
    ("SM", 1863, 1869, "corollary", "sm:cor:fixed", ("Paper.NewFixed.sampling",)),
    ("SM", 1936, 1945, "proposition", "sm:obsprop",
     ("Paper.NewObservable.physical", "Paper.NewObservable.joint")),
    ("SM", 2102, 2117, "proposition", "sm:uniformprop", ("Paper.NewUniform.proposition",)),
    ("SM", 2255, 2257, "proposition", "sm:depth-prop",
     ("Paper.LiteralScale.uniform_scale", "Paper.NewDepth.ending_scale", "Paper.NewBounds.joint")),
)
MODEL_DEFINITION = ("SM", 99, 107, "sm:def:model")
SECTIONS = (
    (96, "sm:model"), (238, "sm:cost"), (321, "sm:blocks"),
    (1501, "sm:losses"), (1824, "sm:channels"), (1860, "sm:marginals"),
    (1926, "sm:observables"), (2061, "sm:uniform"), (2253, "sm:explicit-depth"),
    (2757, "sm:numerics"), (3014, "sm:verification"),
)
# These are explicit demonstration environments. Other proofs are laid
# out in ordinary paragraphs, which remain part of the line-by-line map.
DEMONSTRATIONS = (
    (472, 486), (575, 637), (739, 794), (817, 943), (965, 1012),
    (1131, 1180), (1199, 1219), (1296, 1311), (1835, 1858),
    (1870, 1896), (1946, 2036), (2119, 2251),
)


def read_inputs() -> dict[str, bytes]:
    inputs = {}
    for name in ("arxiv_full.py", "arxiv_s3.py", "manuscript.py", TABLE):
        path = ROOT / name
        if path.is_symlink():
            raise ValueError(f"unexpected symlink {name}")
        inputs[name] = path.read_bytes()
    return inputs


def check_source(source: Path, rows: list[manuscript.Claim]) -> None:
    """Only the two pinned TeX files and Fig1 are consumed from the export."""
    files = arxiv_s3.source_files(Path(source))
    for name, digest in DIGESTS.items():
        if sha256(files[name]).hexdigest() != digest:
            raise ValueError(f"Overleaf input differs from the reviewed version: {name}")
    sources = {s: files[f].decode().splitlines() for s, f in FILES.items()}
    if {s: len(lines) for s, lines in sources.items()} != LENGTHS:
        raise ValueError("unexpected arXiv source lengths")
    if manuscript.stated(sources, rows) != [entry[:4] for entry in ENVIRONMENTS]:
        raise ValueError("changed arXiv theorem environments")
    # The first label binds the statement. The S8 label follows its
    # opening line, and several statements contain further equation labels.
    active = {s: [line.split("%", 1)[0] for line in lines] for s, lines in sources.items()}
    labels = Counter(label for lines in active.values() for line in lines
                     for label in re.findall(r"\\label\{([^}]+)\}", line))
    for src, first, last, _, label, _ in ENVIRONMENTS:
        text = "\n".join(active[src][first-1:last])
        match = re.search(r"\\label\{([^}]+)\}", text)
        if not match or match[1] != label or labels[label] != 1:
            raise ValueError(f"expected {label} at {src} lines {first}–{last}")
    src, a, b, label = MODEL_DEFINITION
    if (labels[label] != 1 or rf"\label{{{label}}}" not in active[src][a-1]
            or r"\begin{definition}" not in active[src][a-1]
            or r"\end{definition}" not in active[src][b-1]):
        raise ValueError(f"changed model definition {label}")
    arxiv_s3.section_numbers(sources["SM"])
    sections = tuple((i, match[1]) for i, line in enumerate(active["SM"], 1)
                     if (match := re.fullmatch(r"\s*\\SMsection\{.*\}\{([^}]+)\}\s*", line)))
    if sections != SECTIONS:
        raise ValueError("changed arXiv section order or labels")
    markers = [(src, i, marker) for src, lines in active.items()
               for i, line in enumerate(lines, 1)
               for marker in re.findall(r"\\(begin|end)\{demonstration\}", line)]
    if markers != [("SM", i, marker) for a, b in DEMONSTRATIONS
                   for i, marker in ((a, "begin"), (b, "end"))]:
        raise ValueError("changed arXiv proof environments")


def validate(inputs: dict[str, bytes], source: Path | None = None) -> list[manuscript.Claim]:
    expected = [(s, i) for s, a, b in SCOPE for i in range(a, b + 1)]
    rows = manuscript.parse_ranges(inputs[TABLE].decode(), LENGTHS, expected)
    for row in rows:
        if row.status == "open":
            raise ValueError(f"open claim at {row.source} line {row.start}")
        if any(n.startswith("Paper.VacuityAudit.") for n in row.names):
            raise ValueError(f"negative control at {row.source} line {row.start}")
    proved = {(r.source, i): r.names for r in rows if r.status in ("checked", "derived")
              for i in range(r.start, r.end + 1)}
    for src, a, b, _, label, required in ENVIRONMENTS:
        refs = set()
        for i in range(a, b + 1):
            if (src, i) not in proved:
                raise ValueError(f"unmapped statement {label} at {src} line {i}")
            refs.update(proved[src, i])
        missing = set(required) - refs
        if missing:
            raise ValueError(f"missing primary proof for {label}: {sorted(missing)}")
    for a, b in DEMONSTRATIONS:
        if not any(("SM", i) in proved for i in range(a + 1, b)):
            raise ValueError(f"unmapped demonstration at SM line {a}")
    for src, line, name in arxiv_s3.ANCHORS:
        if name not in proved.get((src, line), ()):
            raise ValueError(f"missing {name} at {src} line {line}")
    if sha256(inputs[TABLE]).hexdigest() != TABLE_SHA256:
        raise ValueError("arXiv full map changed since review")
    if source is not None:
        check_source(source, rows)
    return rows


def resolve(rows, run, env):
    """Resolve every distinct reference in a single import of the built Paper library."""
    import verify
    refs = arxiv_s3.resolve(rows, run, env)
    # A previously built object may still point to lines which have since
    # moved. Check the local declaration at the returned span. This cannot
    # detect arbitrary changes to a proof body, which require recompilation.
    sources = {}
    for name, (mod, first, last) in refs.items():
        if mod not in sources:
            base = ROOT / verify.BAND_DIR if mod == verify.BAND else ROOT
            path = base / verify.source_path(mod)
            if not path.is_file() or path.is_symlink():
                raise ValueError(f"missing or ambiguous Lean source for {mod}")
            text = verify.strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
            sources[mod] = text.splitlines()
        lines = sources[mod]
        excerpt = "\n".join(lines[first-1:last])
        identifiers = re.findall(r"\b(?:theorem|lemma)\s+([\w'.]+)", excerpt)
        if last > len(lines) or not any(name == n or name.endswith("." + n) for n in identifiers):
            raise ValueError(f"stale Lean source range for {name} in {mod} lines {first}–{last}")
    return refs


def summary(rows, refs, source):
    mode = "matched both TeX files and Fig1" if source is not None else "Overleaf files not supplied"
    names = len({name for row in rows for name in row.names})
    lean = (f"{names} theorem names, Lean resolution skipped" if refs is None
            else f"{len(refs)} distinct Lean theorems resolved")
    counts = Counter(r.status for r in rows)
    return (f"arXiv full ({mode}): {len(rows)} ranges cover {sum(LENGTHS.values())} lines, "
            f"{len(ENVIRONMENTS)} theorem environments, {len(DEMONSTRATIONS)} explicit proofs, {lean}.\n"
            + ", ".join(f"{k} {counts[k]}" for k in manuscript.STATUS) + ".")


def check(inputs, run, env, source=None):
    rows = validate(inputs, source)
    return summary(rows, resolve(rows, run, env), source)


def main(argv=None):
    import verify
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arxiv-source", type=Path, help="Overleaf source directory or ZIP")
    parser.add_argument("--map-only", action="store_true", help="skip Lean declaration resolution")
    parser.add_argument("--json", type=Path, help="write the validated index to a new .json file")
    args = parser.parse_args(argv)
    if args.json and (args.json.suffix.lower() != ".json" or args.json.exists()):
        parser.error("--json requires a new .json file")
    try:
        rows = validate(read_inputs(), args.arxiv_source)
        refs = None if args.map_only else resolve(rows, verify.run, os.environ.copy())
        if args.json:
            data = dict(scope=SCOPE, files=FILES, sha256=DIGESTS, table_sha256=TABLE_SHA256,
                        export_checked=args.arxiv_source is not None, lean_resolved=refs is not None,
                        sections=SECTIONS, environments=ENVIRONMENTS, model_definition=MODEL_DEFINITION,
                        demonstrations=DEMONSTRATIONS,
                        ranges=[asdict(row) for row in rows], locations=refs)
            with args.json.open("x", encoding="utf-8") as out:
                json.dump(data, out, ensure_ascii=False, indent=2)
                out.write("\n")
        print(summary(rows, refs, args.arxiv_source))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
