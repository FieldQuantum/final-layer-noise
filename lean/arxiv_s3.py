#!/usr/bin/env python3
"""Validate the arXiv S3 source map and resolve its references in Lean.

The original V2 source map remains tied to paper/main.tex and paper/SM.tex.
This second map uses the two arXiv files from an Overleaf source export.
The TeX inputs are optional for a repository-only build. In that case the
output explicitly distinguishes checking the map from checking the export.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
from zipfile import BadZipFile, ZipFile

import manuscript

ROOT = Path(__file__).resolve().parent
TABLE = "audit/ArxivS3.tsv"
TABLE_SHA256 = "8166689e2480413508fa85fcc8b76acc50eaa55052493ad7a935da0df11e9cc9"
FILES = {"main": "main_arXiv_version.tex", "SM": "SM_arXiv_version.tex"}
DIGESTS = {
    FILES["main"]: "33ac4c8fc072f721f26e1dbf4269084e05301ce588823ef860848eff787018e3",
    FILES["SM"]: "c22f4d221694c4eb3491e7fe693cd4ec9eb7780b2fc58d0c94cc512b4553685d",
    "assets-12-24/Fig1.png": "2f7393094fec3ce557c9db1c1e5461582afff56819f07ee385572017d2dc5448",
}
SCOPE = (("main", 166, 168), ("main", 436, 543), ("SM", 97, 97), ("SM", 321, 1499))
# These names, line ranges and labels are independent of the contents of TABLE.
LEMMAS = (
    (469, 471, "sm:exchange", "Paper.ArxivLocalInterface.measurement_exchange"),
    (505, 512, "sm:local", "Paper.ReviewS8squareCyclic.fourth_root_family"),
    (566, 573, "aux:local-cut", "Paper.ReviewSlideCyclic.terminal_disintegration"),
    (725, 727, "aux:local-pauli", "Paper.ReviewSlideCyclic.Setup.restricted_comparison"),
    (800, 806, "aux:local-mass", "Paper.ReviewSlideCyclic.Setup.midpoint"),
    (949, 954, "aux:local-cost", "Paper.ArxivLocalInterface.constrained_mass"),
    (1104, 1110, "sm:defect", "Paper.ArxivDefect.fourth_root_joint"),
    (1117, 1119, "aux:defect-rectangle", "Paper.ArxivBox.auxiliary"),
    (1192, 1198, "aux:defect-pattern", "Paper.ArxivPattern.joint_pattern"),
    (1265, 1270, "sm:planar", "Paper.ArxivPlanar.planar_pair"),
    (1292, 1294, "aux:path-boundary", "Paper.ArxivPlanar.path_boundary"),
)
ANCHORS = (
    ("main", 168, "Paper.ArxivFigure.figure_edges"),
    ("main", 529, "Paper.ArxivDefect.fourth_root_joint"),
    ("main", 542, "Paper.ArxivDefect.fourth_root_hole"),
    ("SM", 406, "Paper.ArxivDefect.fourth_root_hole"),
    ("SM", 1237, "Paper.ArxivJoint.partition"),
    ("SM", 1495, "Paper.ArxivDefect.enlarged"),
)


def read_inputs() -> dict[str, bytes]:
    inputs = {}
    for name in ("arxiv_s3.py", TABLE):
        path = ROOT / name
        if path.is_symlink():
            raise ValueError(f"unexpected symlink {name}")
        inputs[name] = path.read_bytes()
    return inputs


def source_files(source: Path) -> dict[str, bytes]:
    """Read just the three pinned files. Never unpack the archive into the repo."""
    if source.is_dir():
        return {name: (source / name).read_bytes() for name in DIGESTS}
    try:
        with ZipFile(source) as archive:
            result = {}
            for name in DIGESTS:
                if archive.namelist().count(name) != 1:
                    raise ValueError(f"missing or duplicate Overleaf file {name}")
                entry = archive.getinfo(name)
                if entry.file_size > 4_000_000:
                    raise ValueError(f"unexpected size for {name}")
                result[name] = archive.read(entry)
            return result
    except BadZipFile as exc:
        raise ValueError(f"bad Overleaf zip {source}") from exc


def section_numbers(lines: list[str]) -> None:
    """Check the two section references that differ between V2 and the export."""
    sections = [line.split("%", 1)[0].strip() for line in lines
                if line.lstrip().startswith(r"\SMsection{")]
    for number, label in ((3, "sm:blocks"), (9, "sm:explicit-depth")):
        if len(sections) < number or not sections[number-1].endswith("{" + label + "}"):
            raise ValueError(f"expected {label} in arXiv S{number}")
    if r"\ref{sm:explicit-depth}" not in lines[1498].split("%", 1)[0]:
        raise ValueError("missing forward reference to S9 on SM line 1499")


def check_source(source: Path, rows: list[manuscript.Claim]) -> None:
    files = source_files(source)
    for name, digest in DIGESTS.items():
        if sha256(files[name]).hexdigest() != digest:
            raise ValueError(f"Overleaf input differs from the reviewed version: {name}")
    section_numbers(files[FILES["SM"]].decode().splitlines())
    # Preserve line numbers while excluding other sections from the scan.
    selected = {s: [""] * n for s, n in LENGTHS.items()}
    for s, a, b in SCOPE:
        src = files[FILES[s]].decode().splitlines()
        if len(src) != LENGTHS[s]:
            raise ValueError(f"unexpected line count in {s}")
        selected[s][a-1:b] = src[a-1:b]
    actual = manuscript.stated(selected, rows)
    expected = [("SM", a, b, "auxlemma" if label.startswith("aux:") else "lemma")
                for a, b, label, _ in LEMMAS]
    if actual != expected:
        raise ValueError("different arXiv S3 theorem environments")
    for a, _, label, _ in LEMMAS:
        if r"\label{" + label + "}" not in selected["SM"][a-1].split("%", 1)[0]:
            raise ValueError(f"missing {label} on SM line {a}")


LENGTHS = {"main": 641, "SM": 3190}


def validate(inputs: dict[str, bytes], source: Path | None = None) -> list[manuscript.Claim]:
    expected = [(s, i) for s, a, b in SCOPE for i in range(a, b+1)]
    rows = manuscript.parse_ranges(inputs[TABLE].decode(), LENGTHS, expected)
    proved = {(r.source, i): r.names for r in rows if r.status in ("checked", "derived")
              for i in range(r.start, r.end+1)}
    for a, b, label, name in LEMMAS:
        if any(("SM", i) not in proved for i in range(a, b+1)):
            raise ValueError(f"missing statement lines for {label}")
        if not any(name in proved["SM", i] for i in range(a, b+1)):
            raise ValueError(f"missing primary proof of {label}")
    for s, i, name in ANCHORS:
        if name not in proved.get((s, i), ()):
            raise ValueError(f"missing {name} at {s} line {i}")
    if rows[-1].title != "Forward reference to S9":
        raise ValueError("expected the arXiv forward reference to S9")
    if sha256(inputs[TABLE]).hexdigest() != TABLE_SHA256:
        raise ValueError("arXiv S3 map changed since review")
    if source is not None:
        check_source(source, rows)
    return rows


def resolve(rows, run, env):
    names, code = manuscript.script(rows)
    output = run(["lean", "-j1", "-DwarningAsError=true", "--stdin"], env=env, stdin=code)
    return manuscript.locations(names, output)


def summary(rows, refs, source):
    mode = "matched both TeX files and Fig1" if source else "map only, Overleaf files not supplied"
    return (f"arXiv S3 ({mode}): {len(rows)} ranges, {sum(r.end-r.start+1 for r in rows)} lines, "
            f"{len(LEMMAS)} lemma environments, {len(refs)} distinct Lean theorem references.")


def check(inputs, run, env, source=None):
    rows = validate(inputs, source)
    return summary(rows, resolve(rows, run, env), source)


def main():
    import os
    import verify
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arxiv-source", type=Path, help="Overleaf zip or source directory")
    parser.add_argument("--json", type=Path, help="write source ranges and Lean declaration locations")
    args = parser.parse_args()
    if args.json and args.json.suffix.lower() != ".json":
        parser.error("--json requires a .json file")
    rows = validate(read_inputs(), args.arxiv_source)
    refs = resolve(rows, verify.run, os.environ.copy())
    print(summary(rows, refs, args.arxiv_source))
    if args.json:
        data = dict(scope=SCOPE, files=FILES, sha256=DIGESTS, export_checked=args.arxiv_source is not None,
                    lemmas=LEMMAS, ranges=[asdict(row) for row in rows], locations=refs)
        args.json.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
