#!/usr/bin/env python3
"""Offline link checks for this pinned arXiv export, without running TeX.

The restricted scanner understands the two source files, their figure macros
and their counter conventions. It does not attempt arbitrary TeX expansion.
Without an export, recheck the metadata snapshot and report its known issues.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
from zipfile import BadZipFile, ZipFile

from arxiv_s3 import DIGESTS, FILES


SNAPSHOT = Path(__file__).resolve().parent / "audit" / "ArxivLinks.json"
SNAPSHOT_SHA256 = "27529d681b09fff62bf748cfe2cf3024eef5e716716fffb5d81b35af6a4aeac5"
ASSETS = "assets-12-24/"
DORMANT = ASSETS + "Fig4.pdf"
KNOWN = (
    ("main", 18, "metadata-title", "Fragility of quantum advantage in shallow random circuits"),
    *(("SM", line, "missing-label", "fig:resource") for line in (236, 3016, 3143, 3152, 3178)),
)
MAX_FILE = 4_000_000


def read_export(source: Path, digests: dict[str, str]) -> dict[str, bytes]:
    """Read pinned paths only. Duplicate zip members and shadow graphics fail closed."""
    for name in digests:
        path = PurePosixPath(name)
        if (path.is_absolute() or not path.parts or ".." in path.parts or
                str(path) != name or "\\" in name or ":" in name):
            raise ValueError(f"invalid source path {name}")
    shadows = {Path(n).name for n in digests if n.startswith(ASSETS) and n.endswith((".pdf", ".png"))}
    files = {}
    if source.is_dir():
        if any((source / n).exists() for n in shadows):
            raise ValueError("root graphics shadow the pinned graphicspath")
        for name in digests:
            path = source / name
            if (not path.is_file() or path.is_symlink() or (path.parent.is_symlink() and path.parent != source)
                    or path.stat().st_size > MAX_FILE):
                raise ValueError(f"missing or invalid source {name}")
            files[name] = path.read_bytes()
    else:
        with ZipFile(source) as z:
            counts = Counter(z.namelist())
            if shadows.intersection(counts):
                raise ValueError("root graphics shadow the pinned graphicspath")
            for name in digests:
                if counts[name] != 1:
                    raise ValueError(f"missing or duplicate zip entry {name}")
                info = z.getinfo(name)
                if info.file_size > MAX_FILE or stat.S_ISLNK(info.external_attr >> 16) or info.flag_bits & 1:
                    raise ValueError(f"invalid zip entry {name}")
                files[name] = z.read(info)
    for name, expected in digests.items():
        if sha256(files[name]).hexdigest() != expected:
            raise ValueError(f"source digest mismatch for {name}")
    return files


def uncomment(text: str) -> str:
    # \% is literal. A percent after an even number of backslashes starts a comment.
    return re.sub(r"(?<!\\)((?:\\\\)*)%[^\n]*", r"\1", text)


def line(text: str, index: int) -> int:
    return 1 + text.count("\n", 0, index)


DEFINITION = re.compile(r"\\(?:new|renew|provide)command\s*\{\\([A-Za-z]+)\}\s*(?:\[\d+\]\s*)?\{")


def definitions(text: str) -> tuple[str, dict[str, tuple[int, str]]]:
    """Hide unexpanded command bodies, retaining source line positions."""
    defs = {}
    parts = []
    end = 0
    for m in DEFINITION.finditer(text):
        if m.start() < end:
            continue
        parts.append(text[end:m.start()])
        depth = 1
        for token in re.finditer(r"\\.|[{}]", text[m.end():]):
            depth += (token[0] == "{") - (token[0] == "}")
            if not depth:
                end = m.end() + token.end()
                break
        else:
            raise ValueError(f"unclosed macro {m[1]}")
        defs[m[1]] = (line(text, m.end()), text[m.end():end-1])
        parts.append(re.sub(r"[^\n]", " ", text[m.start():end]))
    return "".join(parts) + text[end:], defs


# One counter increment per numbered align row. Preserve all original line breaks.
def align_rows(match: re.Match) -> str:
    rows = re.split(r"\\\\", match[1])
    return "".join((r"\begin{equation}" if not re.search(r"\\(?:nonumber|notag)\b", row) else "")
                   + row for row in rows)


COUNTERS = re.compile(
    r"\\(SMsection|SMextension)\s*\{[^{}]*\}\s*\{([^{}]+)\}|"
    r"\\begin\{(figure\*?|table\*?|equation|lemma|auxlemma|theorem|corollary|proposition|definition)\}|"
    r"\\(label|tag)\s*\{([^{}]+)\}|(\\subsection\*\{)"
)


def labels(text: str, doc: str) -> dict:
    """Count the manuscript's numbered environments, including explicit tag 11a."""
    text = re.sub(r"\\begin\{align\}(.*?)\\end\{align\}", align_rows, text, flags=re.S)
    counter = Counter()
    result = {}
    current = section = ""
    prefix = "S" if doc == "SM" else ""
    for m in COUNTERS.finditer(text):
        if m[1]:
            if m[1] == "SMsection":
                counter["section"] += 1
                counter["extension"] = 0
                current = f"S{counter['section']}"
            else:
                counter["extension"] += 1
                current = f"S{counter['section']}{chr(64 + counter['extension'])}"
            section = current
            name = m[2]
        elif m[3]:
            kind = m[3].rstrip("*")
            counter[kind] += 1
            if kind == "lemma":
                counter["auxlemma"] = 0
            current = prefix + str(counter[kind])
            if kind == "auxlemma":
                current = f"{prefix}{counter['lemma']}.{counter[kind]}"
            elif kind == "table" and not prefix:
                current = ("I", "II", "III", "IV", "V")[counter[kind] - 1]
            continue
        elif m[6]:
            # A starred heading inherits the outer section label, not an equation.
            current = section
            continue
        elif m[4] == "tag":
            current = m[5]
            continue
        else:
            name = m[5]
        if name in result:
            raise ValueError(f"duplicate label {name} in {doc}")
        result[name] = [line(text, m.start()), current]
    return result


LINK = re.compile(
    r"\\(eqref|ref\*?|autoref|pageref|smref|smeq|paperref|papereq)\s*\{([^{}]+)\}"
    r"(?:\s*\{(\{[^{}]*\}|[^{}]*)\})?|\\hyperref\[([^\]]+)\]"
)
CROSS = {"smref": "SM", "smeq": "SM", "paperref": "main", "papereq": "main"}
CITE = re.compile(r"\\(?:cite[a-z]*|nocite)\*?(?:\[[^\]]*\]){0,2}\s*\{([^{}]+)\}")
GRAPHIC = re.compile(r"\\includegraphics\*?(?:\[[^\]]*\])?\s*\{([^{}]+)\}")
INPUT = re.compile(r"\\(?:input|include)\s*\{([^{}]+)\}")
BIB = re.compile(r"\\bibliography\s*\{([^{}]+)\}")


def title(text: str, pattern: str) -> list:
    hits = list(re.finditer(pattern, text))
    if len(hits) != 1:
        raise ValueError(f"expected one title matching {pattern}")
    m = hits[0]
    return [line(text, m.start()), " ".join(m[1].split())]


def collect(files: dict[str, bytes]) -> dict:
    """Build metadata only. No paper prose, images or bibliography text are copied."""
    docs = {}
    for doc, filename in FILES.items():
        text, _ = definitions(uncomment(files[filename].decode()))
        printed = title(text, r"\\title\{([^{}]+)\}" if doc == "main" else
                        r"\\bfseries\s+(?!Supplemental Material\\par)([^\n{}]+?)\\par")
        pdf = title(text, r"\bpdftitle\s*=\s*\{([^{}]*)\}")
        graphics = re.findall(r"\\graphicspath\s*\{\{([^{}]+)\}\}", text)
        if len(graphics) != 1:
            raise ValueError(f"expected one graphicspath in {doc}")
        paths, macros, bibfiles, keys = [], {}, [], []
        for name in INPUT.findall(text):
            path = name if name.endswith(".tex") else name + ".tex"
            if path not in files:
                raise ValueError(f"missing input {path}")
            paths.append(path)
            body, defs = definitions(uncomment(files[path].decode()))
            if INPUT.search(body):
                raise ValueError(f"unreviewed nested input in {path}")
            for key, (start, fragment) in defs.items():
                if key in macros:
                    raise ValueError(f"duplicate figure command {key}")
                macros[key] = (path, start, fragment)
        for names in BIB.findall(text):
            for name in names.split(","):
                path = name.strip() + ".bib"
                if path not in files:
                    raise ValueError(f"missing bibliography {path}")
                bibfiles.append(path)
                entries = re.findall(r"(?im)^\s*@(?!comment\b|string\b|preamble\b)\w+\s*[{(]\s*([^, \t\n]+)\s*,",
                                     uncomment(files[path].decode()))
                keys.extend(entries)
        if not bibfiles or not keys:
            raise ValueError(f"empty bibliography in {doc}")
        links, cites, images, calls = [], [], [], []
        fragments = [(doc, 1, text)]
        # Visit the literal bodies of macros actually called, including the
        # starred references in LocalProofMap. Ignore dormant data-plot macros.
        for origin, offset, fragment in fragments:
            for key in re.findall(r"\\([A-Za-z]+)", fragment):
                if key in macros and key not in calls:
                    calls.append(key)
                    fragments.append(macros[key])
            for m in LINK.finditer(fragment):
                cmd = m[1] or "hyperref"
                fallback = (m[3] or "").strip("{}") if cmd in CROSS else ""
                if cmd in CROSS and not fallback:
                    raise ValueError(f"missing fallback in {origin}")
                links.append([origin, offset + line(fragment, m.start()) - 1, cmd, m[2] or m[4], fallback])
            for m in CITE.finditer(fragment):
                for key in m[1].split(","):
                    cites.append([origin, offset + line(fragment, m.start()) - 1, key.strip()])
            for m in GRAPHIC.finditer(fragment):
                path = m[1] if m[1] in files else graphics[0] + m[1]
                if path not in files:
                    raise ValueError(f"missing graphic {path}")
                images.append([origin, offset + line(fragment, m.start()) - 1, path])
        docs[doc] = dict(labels=labels(text, doc), links=links, citations=cites, keys=sorted(keys),
                         images=images, inputs=paths, macros=calls, bibliography=bibfiles,
                         title=printed, pdf_title=pdf)
    return {"sha256": {k: sha256(v).hexdigest() for k, v in files.items()}, "documents": docs}


def issues(data: dict) -> list[tuple[str, int, str, str]]:
    """Audit local and combined builds, including cross-file fallback numbers."""
    docs = data["documents"]
    results = []
    for key in sorted(docs["main"]["labels"].keys() & docs["SM"]["labels"].keys()):
        results.append(("SM", docs["SM"]["labels"][key][0], "label-collision", key))
    for doc in ("main", "SM"):
        info = docs[doc]
        target = docs["main"]["title"][1]
        if info["title"][1] != target:
            results.append((doc, info["title"][0], "printed-title", info["title"][1]))
        pdf_target = target if doc == "main" else "Supplemental Material for " + target
        if info["pdf_title"][1] != pdf_target:
            results.append((doc, info["pdf_title"][0], "metadata-title", info["pdf_title"][1]))
        for origin, number, cmd, key, fallback in info["links"]:
            dest = docs[CROSS.get(cmd, doc)]["labels"]
            if key not in dest:
                results.append((origin, number, "missing-label", key))
            elif cmd in CROSS and dest[key][1] != fallback:
                results.append((origin, number, "fallback", f"{key} {fallback} != {dest[key][1]}"))
        for key, n in sorted(Counter(info["keys"]).items()):
            if n > 1:
                results.append((doc, 0, "duplicate-key", key))
        for origin, number, key in info["citations"]:
            if key not in info["keys"]:
                results.append((origin, number, "missing-citation", key))
    return results


def check(source: Path | None = None) -> dict:
    """Verify the pinned snapshot, optionally regenerating it from the export."""
    raw = SNAPSHOT.read_bytes()
    if sha256(raw).hexdigest() != SNAPSHOT_SHA256:
        raise ValueError("arXiv link metadata changed")
    data = json.loads(raw)
    pins, docs = data["sha256"], data["documents"]
    if any(pins.get(k) != digest for k, digest in DIGESTS.items()):
        raise ValueError("arXiv source pins disagree with the proof index")
    if source is not None and collect(read_export(source, pins)) != data:
        raise ValueError("source-derived link records differ from the snapshot")

    graphics = {path for info in docs.values() for _, _, path in info["images"]}
    inputs = {name for info in docs.values() for name in info["inputs"]}
    bibliographies = {name for info in docs.values() for name in info["bibliography"]}
    active = graphics | inputs | bibliographies | set(FILES.values())
    if set(pins) != active | {DORMANT} or DORMANT in active:
        raise ValueError("inconsistent asset inventory")
    findings = issues(data)
    if tuple(findings) != KNOWN:
        raise ValueError(f"unexpected findings {findings}")
    cites = [k for info in docs.values() for _, _, k in info["citations"]]
    refs = [item for info in docs.values() for item in info["links"]]
    return dict(source_checked=source is not None, sha256=pins, label_count=sum(
        len(info["labels"]) for info in docs.values()), reference_count=len(refs),
        cross_file_count=sum(cmd in CROSS for _, _, cmd, _, _ in refs),
        dangling_count=sum(code == "missing-label" for _, _, code, _ in findings),
        citation_count=len(cites), distinct_citations=len(set(cites)),
        bibliography_keys=len({k for info in docs.values() for k in info["keys"]}),
        active_graphics=sorted(graphics), tex_inputs=sorted(inputs),
        inactive_graphic=DORMANT, printed_title=docs["main"]["title"][1],
        findings=[dict(source=doc, line=n, code=code, value=value) for doc, n, code, value in findings])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arxiv-source", type=Path, help="Overleaf export folder or ZIP at its original root")
    parser.add_argument("--strict", action="store_true", help="exit 1 even for the six documented findings")
    parser.add_argument("--json", action="store_true", help="print the structured summary")
    args = parser.parse_args(argv)
    try:
        report = check(args.arxiv_source)
    except (BadZipFile, OSError, KeyError, ValueError, RuntimeError) as exc:
        print(f"Link check failed: {exc}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"Checked {len(report['sha256'])} files from the supplied export." if report["source_checked"]
              else "Checked pinned link metadata only. No source export was inspected.")
        print(f"{report['label_count']} active labels, {report['reference_count']} references "
              f"({report['cross_file_count']} across files), {report['dangling_count']} unresolved.")
        print(f"{report['citation_count']} citation keys in use ({report['distinct_citations']} distinct), "
              f"{report['bibliography_keys']} bibliography entries.")
        print(f"{len(report['tex_inputs'])} TeX inputs and {len(report['active_graphics'])} active graphics. "
              f"{DORMANT} exists in the pinned export but its figure is commented out.")
        print(f"Printed title: {report['printed_title']}")
        print("Known unresolved findings:")
        for issue in report["findings"]:
            print("  {source}:{line}  {code}  {value}".format(**issue))
    return int(args.strict and bool(report["findings"]))


if __name__ == "__main__":
    raise SystemExit(main())
