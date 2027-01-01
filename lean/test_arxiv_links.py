"""Tiny in-memory TeX fixtures and the pinned metadata. No source export needed."""
from contextlib import redirect_stdout, redirect_stderr
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import warnings
from zipfile import ZipFile

import arxiv_links as a


def fixture():
    return {
        a.FILES["main"]: br"""pdftitle={Title}
\title{Title}
\graphicspath{{assets-12-24/}}
\begin{figure*}\includegraphics[width=\linewidth]{plot.png}\caption{\label{fig:plot}}\end{figure*}
% \label{fig:old}
\begin{equation*}\tag{11a}\label{eq:manual}\end{equation*}
\smref{sm:section}{S1}. \smeq{sm:first}{S1}. \cite{Author, Book}
\bibliography{assets-12-24/references}
""",
        a.FILES["SM"]: br"""pdftitle={Supplemental Material for Title}
{\bfseries Title\par}
\graphicspath{{assets-12-24/}}
\input{assets-12-24/schematic}
\newcommand{\SMsection}[2]{\section*{#1}\label{#2}}
\newcommand{\paperref}[2]{\ref*{main:#1}}
\SMsection{First}{sm:section}
\SMextension{Step}{sm:step}
\begin{align}x &= a\nonumber\\
 y &= b\label{sm:first}\\ z &= c\label{sm:second}\end{align}
\begin{lemma}\label{sm:lemma}\end{lemma}
\begin{auxlemma}\label{aux:one}\end{auxlemma}
\paperref{fig:plot}{1} \papereq{eq:manual}{{11a}}
\hyperref[sm:section]{first} \Diagram
\SMsection{Second}{sm:other}
\SMextension{Restart}{sm:next}
\bibliography{assets-12-24/references}
""",
        a.ASSETS + "schematic.tex": br"""\newcommand{\Unused}{\ref{missing}\includegraphics{dead.png}}
\newcommand{\Diagram}{\Inner}
\newcommand{\Inner}{\ref*{aux:one}}
""",
        a.ASSETS + "references.bib": b"@article{Author, title={A}}\n@book{Book, title={B}}\n",
        a.ASSETS + "plot.png": b"sample bytes",
    }


class LinkTests(unittest.TestCase):
    def test_snapshot_and_strict_mode(self):
        info = a.check()
        self.assertFalse(info["source_checked"])
        self.assertEqual(len(info["sha256"]), 15)
        self.assertEqual((info["label_count"], info["reference_count"], info["cross_file_count"]),
                         (127, 442, 86))
        self.assertEqual((info["citation_count"], info["distinct_citations"], info["bibliography_keys"]),
                         (92, 48, 90))
        self.assertNotIn(a.DORMANT, info["active_graphics"])
        self.assertIn("figures-main/Fig3.pdf", info["active_graphics"])
        self.assertNotIn(a.ASSETS + "Fig3.png", info["sha256"])
        self.assertEqual((len(info["active_graphics"]), len(info["tex_inputs"])), (8, 3))
        self.assertEqual([f["line"] for f in info["findings"]], [18, 237, 3020, 3149, 3159, 3186])
        out = StringIO()
        with redirect_stdout(out):
            self.assertEqual(a.main([]), 0)
        self.assertIn("No source export was inspected", out.getvalue())
        self.assertEqual(out.getvalue().count("missing-label  fig:resource"), 5)
        out = StringIO()
        with redirect_stdout(out):
            self.assertEqual(a.main(["--strict", "--json"]), 1)
        self.assertEqual(json.loads(out.getvalue()), info)

    def test_snapshot_tampering(self):
        with patch.object(a, "SNAPSHOT_SHA256", "0" * 64):
            with self.assertRaisesRegex(ValueError, "metadata changed"):
                a.check()
        with patch.object(a, "KNOWN", ()):
            with self.assertRaisesRegex(ValueError, "unexpected findings"):
                a.check()

    def test_active_macro_and_counters(self):
        data = a.collect(fixture())
        self.assertEqual(a.issues(data), [])
        sm, main = data["documents"]["SM"], data["documents"]["main"]
        self.assertNotIn("fig:old", main["labels"])
        self.assertEqual(main["labels"]["eq:manual"][1], "11a")
        self.assertEqual(sm["labels"]["aux:one"][1], "S1.1")
        self.assertEqual(sm["labels"]["sm:second"][1], "S2")
        self.assertEqual(sm["labels"]["sm:step"][1], "S1A")
        self.assertEqual(sm["labels"]["sm:next"][1], "S2A")
        self.assertEqual(sm["macros"], ["Diagram", "Inner"])
        self.assertEqual(sm["links"][-1], [a.ASSETS + "schematic.tex", 3, "ref*", "aux:one", ""])
        self.assertEqual(len(sm["links"]), 4)
        self.assertEqual(len(main["citations"]), 2)

    def test_comments(self):
        self.assertEqual(a.uncomment(r"x\% y%hidden"), r"x\% y")
        self.assertEqual(a.uncomment("abc\\\\%not active\nnext"), "abc\\\\\nnext")
        with self.assertRaisesRegex(ValueError, "unclosed macro"):
            a.definitions(r"\newcommand{\Bad}{\ref{wrong}")

    def test_broken_references(self):
        files = fixture()
        files[a.FILES["SM"]] += br"""
\label{fig:plot} \paperref{fig:old}{4} \papereq{eq:manual}{12}
\cite{Absent} \ref{eq:manual}
"""
        files[a.ASSETS + "references.bib"] += b"@misc{Author, year={1985}}\n"
        findings = a.issues(a.collect(files))
        self.assertEqual({item[2] for item in findings}, {"label-collision", "missing-label",
                                                          "fallback", "missing-citation", "duplicate-key"})
        self.assertEqual({item[3] for item in findings if item[2] == "missing-label"},
                         {"fig:old", "eq:manual"})
        files[a.FILES["SM"]] += br"\label{sm:section}"
        with self.assertRaisesRegex(ValueError, "duplicate label"):
            a.collect(files)

    def test_missing_assets_and_metadata(self):
        for name in ("schematic.tex", "plot.png", "references.bib"):
            files = fixture()
            del files[a.ASSETS + name]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing"):
                a.collect(files)
        files = fixture()
        files[a.FILES["main"]] = files[a.FILES["main"]].replace(b"pdftitle={Title}", b"pdftitle={Old}")
        self.assertEqual(a.issues(a.collect(files)), [("main", 1, "metadata-title", "Old")])

    def test_directory_and_zip(self):
        files = fixture()
        pins = {name: sha256(body).hexdigest() for name, body in files.items()}
        with tempfile.TemporaryDirectory() as d:
            directory, archive = Path(d), Path(d) / "source.zip"
            with ZipFile(archive, "w") as z:
                for name, content in files.items():
                    path = directory / name
                    path.parent.mkdir(exist_ok=True, parents=True)
                    path.write_bytes(content)
                    z.writestr(name, content)
            self.assertEqual(a.read_export(directory, pins), files)
            self.assertEqual(a.read_export(archive, pins), files)
            with patch.object(a, "MAX_FILE", 3):
                for source in (directory, archive):
                    with self.assertRaisesRegex(ValueError, "invalid"):
                        a.read_export(source, pins)
            with self.assertRaisesRegex(ValueError, "invalid source path"):
                a.read_export(archive, {"../source.tex": ""})
            with warnings.catch_warnings(), ZipFile(archive, "a") as z:
                warnings.simplefilter("ignore", UserWarning)
                z.writestr(a.FILES["SM"], files[a.FILES["SM"]])
            with self.assertRaisesRegex(ValueError, "duplicate zip"):
                a.read_export(archive, pins)
            (directory / a.FILES["main"]).write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                a.read_export(directory, pins)
            (directory / "plot.png").write_bytes(b"shadow")
            with self.assertRaisesRegex(ValueError, "shadow"):
                a.read_export(directory, pins)
            with redirect_stderr(StringIO()):
                self.assertEqual(a.main(["--arxiv-source", str(directory)]), 2)


if __name__ == "__main__":
    unittest.main()
