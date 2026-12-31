"""Small regression tests for the full arXiv map. No Lean rebuild is needed."""
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch
from zipfile import ZipFile

import arxiv_full as a
import manuscript


class ReviewedIndex(unittest.TestCase):
    def test_real_map(self):
        rows = a.validate(a.read_inputs())
        self.assertEqual(a.LENGTHS, {"main": 641, "SM": 3190})
        self.assertEqual(sum(row.end - row.start + 1 for row in rows), 3831)
        self.assertEqual(Counter(entry[0] for entry in a.ENVIRONMENTS), {"main": 5, "SM": 18})
        self.assertEqual(Counter(entry[3] for entry in a.ENVIRONMENTS),
                         {"theorem": 4, "lemma": 5, "auxlemma": 7, "corollary": 4, "proposition": 3})
        self.assertEqual(len({entry[4] for entry in a.ENVIRONMENTS}), 23)
        self.assertEqual(len(a.DEMONSTRATIONS), 12)
        self.assertEqual(len(a.SECTIONS), 11)
        self.assertNotIn("open", {row.status for row in rows})
        self.assertTrue({"derived", "external", "empirical"} <= {row.status for row in rows})
        self.assertTrue({"Paper.NewBasic.theorem_one", "Paper.NewSampler.fixed",
                         "Paper.NewSampler.uniform"} <= set(manuscript.script(rows)[0]))


def fixture():
    """A small synthetic map retaining all real anchor coordinates."""
    anchors = {}
    for src, first, last, _, _, names in a.ENVIRONMENTS:
        # Keep the last line independent to exercise partial coverage.
        anchors[src, first] = last - 1, " ".join(names)
        anchors[src, last] = last, "Paper.End.ok"
    for first, _ in a.DEMONSTRATIONS:
        anchors["SM", first + 1] = first + 1, "Paper.Step.ok"
    for src, line, name in a.arxiv_s3.ANCHORS:
        anchors[src, line] = line, name
    lines = []
    for src, n in a.LENGTHS.items():
        start = 1
        for (key, first), (last, names) in sorted(anchors.items()):
            if src != key:
                continue
            if start < first:
                lines.append(f"{src}\t{start}\t{first-1}\tcontext\tText\t-\tExplanation")
            lines.append(f"{src}\t{first}\t{last}\tchecked\tClaim\t{names}\tProof")
            start = last + 1
        lines.append(f"{src}\t{start}\t{n}\tcontext\tEnd\t-\tEnd of source")
    return ("\n".join(lines) + "\n").encode()


class MapTests(unittest.TestCase):
    def setUp(self):
        self.data = fixture()
        self.inputs = {a.TABLE: self.data}
        digest = patch.object(a, "TABLE_SHA256", sha256(self.data).hexdigest())
        digest.start()
        self.addCleanup(digest.stop)
        self.rows = a.validate(self.inputs)

    def changed(self, old, new):
        self.assertIn(old.encode(), self.data)
        return {a.TABLE: self.data.replace(old.encode(), new.encode(), 1)}

    def test_bad_coverage_and_status(self):
        for old, new, error in (
            ("main\t1\t167", "main\t1\t166", "coverage"),
            ("main\t1\t167", "main\t1\t168", "coverage"),
            ("context", "open", "open claim"),
            ("Text\t-", "Text\tPaper.VacuityAudit.bad", "negative control"),
            ("Claim\tPaper.", "Claim\tMathlib.", "invalid theorem list"),
            ("Paper.NewBasic.theorem_one", "Paper.NewBasic.theorem_one Paper.NewBasic.theorem_one",
             "invalid theorem list"),
            ("Explanation", "New claim", "changed since review"),
        ):
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, error):
                a.validate(self.changed(old, new))

    def test_anchor_and_statement_coverage(self):
        for old, new, error in (
            ("Paper.NewSampler.fixed", "Paper.NewSampler.uniform", "primary proof for thm:main2"),
            ("main\t239\t239\tchecked", "main\t239\t239\tcontext", "unmapped statement"),
            ("Paper.ArxivBox.auxiliary", "Paper.X.y", "primary proof for aux:defect-rectangle"),
            ("Paper.ArxivFigure.figure_edges", "Paper.X.y", "at main line 168"),
            ("SM\t473\t473\tchecked", "SM\t473\t473\texternal", "unmapped demonstration"),
        ):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, error):
                a.validate(self.changed(old, new))

    def test_resolver_requires_actual_theorem_locations(self):
        names, script = manuscript.script(self.rows)
        self.assertIn(".thmInfo", script)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "Paper").mkdir()
        path = root / "Paper/Module.lean"
        path.write_text("".join(f"theorem {name} : True := trivial\n" for name in names))
        location = patch.object(a, "ROOT", root)
        location.start()
        self.addCleanup(location.stop)
        transcript = "".join(f"{name} Paper.Module {i} {i}\n" for i, name in enumerate(names, 1))
        run = Mock(return_value=transcript)
        report = a.check(self.inputs, run, {})
        self.assertIn("Overleaf files not supplied", report)
        self.assertIn(f"{len(names)} distinct Lean theorems resolved", report)
        run.assert_called_once_with(["lean", "-j1", "-DwarningAsError=true", "--stdin"],
                                    env={}, stdin=script)
        for broken in ("", transcript + transcript, transcript.replace("Paper.Module", "Mathlib.Foo"),
                       transcript.replace("Paper.Module", "Paper.VacuityAudit")):
            with self.subTest(broken=broken[:80]), self.assertRaises(ValueError):
                a.check(self.inputs, Mock(return_value=broken), {})

        # A comment retaining the old theorem name is insufficient.
        path.write_text("-- " + path.read_text())
        with self.assertRaisesRegex(ValueError, "stale Lean source"):
            a.check(self.inputs, run, {})

    def test_map_only_does_not_claim_lean_resolution(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(a, "read_inputs", return_value=self.inputs), \
                patch.object(a, "resolve") as resolve, redirect_stdout(StringIO()) as out:
            path = Path(folder) / "map.json"
            args = ["--map-only", "--json", str(path)]
            a.main(args)
            resolve.assert_not_called()
            self.assertIn("Lean resolution skipped", out.getvalue())
            data = json.loads(path.read_text())
            self.assertFalse(data["export_checked"])
            self.assertFalse(data["lean_resolved"])
            self.assertIsNone(data["locations"])
            self.assertEqual(len(data["environments"]), 23)
            with redirect_stderr(StringIO()), self.assertRaises(SystemExit):
                a.main(args)

    def test_source_inventory(self):
        sources = {src: [""] * n for src, n in a.LENGTHS.items()}
        for src, first, last, kind, label, _ in a.ENVIRONMENTS:
            lines = sources[src]
            lines[first - 1] = r"\begin{" + kind + "}"
            lines[first - 1 + int(label == "sm:uniformprop")] += r"\label{" + label + "}"
            lines[last - 1] = r"\end{" + kind + "}"
        sm = sources["SM"]
        sm[98] = r"\begin{definition}\label{sm:def:model}"
        sm[106] = r"\end{definition}"
        for first, label in a.SECTIONS:
            sm[first - 1] = r"\SMsection{Section}{" + label + "}"
        for first, last in a.DEMONSTRATIONS:
            sm[first - 1], sm[last - 1] = r"\begin{demonstration}", r"\end{demonstration}"
        sm[1498] = r"See \ref{sm:explicit-depth}."
        sm[2107] = r"\label{sm:eq:uniformfixed}"
        sm[31] = r"% \begin{theorem}"

        def scan():
            data = {a.FILES[k]: ("\n".join(lines) + "\n").encode() for k, lines in sources.items()}
            with patch.object(a.arxiv_s3, "source_files", return_value=data), \
                    patch.object(a, "DIGESTS", {k: sha256(v).hexdigest() for k, v in data.items()}):
                a.validate(self.inputs, Path("."))

        scan()
        for src, at, replacement, error in (
            ("main", 237, r"\begin{theorem}\label{other}", "thm:main2"),
            ("main", 17, r"\label{thm:main}", "thm:main"),
            ("SM", 99, r"\begin{definition}\label{other}", "sm:def:model"),
            ("SM", 2103, r"% \label{sm:uniformprop}", "sm:uniformprop"),
            ("SM", 2117, "", "theorem environments"),
            ("SM", 1499, r"See \ref{sm:numerics}", "reference to S9"),
            ("SM", 3014, r"\SMsection{Old section}{sm:explicit-depth}", "section order"),
            ("SM", 2119, "% deleted", "proof environments"),
        ):
            lines = sources[src]
            original = lines[at - 1]
            lines[at - 1] = replacement
            with self.subTest(src=src, at=at), self.assertRaisesRegex(ValueError, error):
                scan()
            lines[at - 1] = original

    def test_wrong_export_rejected_in_both_formats(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            archive = root / "export.zip"
            with ZipFile(archive, "w") as z:
                for name in a.DIGESTS:
                    f = root / name
                    f.parent.mkdir(exist_ok=True, parents=True)
                    f.write_bytes(b"wrong export")
                    z.writestr(name, f.read_bytes())
            for source in (root, archive):
                with self.subTest(source=source), self.assertRaisesRegex(ValueError, "differs"):
                    a.validate(self.inputs, source)


if __name__ == "__main__":
    unittest.main()
