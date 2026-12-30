"""Regression checks for the separate S3 arXiv index and export reader."""
from collections import Counter
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import warnings
from zipfile import ZipFile

import arxiv_review
import arxiv_s3 as a
import manuscript
import verify
import verify_paper


class ArxivMapTests(unittest.TestCase):
    def setUp(self):
        self.inputs = a.read_inputs()
        self.rows = a.validate(self.inputs)

    def changed(self, old, new):
        table = self.inputs[a.TABLE]
        self.assertIn(old.encode(), table)
        return {**self.inputs, a.TABLE: table.replace(old.encode(), new.encode())}

    def test_scope(self):
        self.assertEqual(Counter(r.status for r in self.rows),
                         {"checked": 222, "context": 24, "external": 1})
        self.assertEqual(sum(r.end - r.start + 1 for r in self.rows), 1291)
        self.assertEqual(len(a.LEMMAS), 11)
        self.assertEqual(len(manuscript.script(self.rows)[0]), 936)
        self.assertEqual(a.SCOPE[-1], ("SM", 321, 1499))
        self.assertIn("map only", a.summary(self.rows, {}, None))
        self.assertTrue(self.inputs.items() <= verify.controls(True).items())

    def test_all_defect_entries(self):
        target = {n for _, _, label, n in a.LEMMAS if label.startswith(("aux:defect", "sm:defect"))}
        self.assertEqual(len(target), 3)
        self.assertTrue(target <= set(verify_paper.HEADLINE_THEOREMS))
        deps = verify_paper.PATHS["Paper.ArxivDefect.fourth_root_joint"]
        for name in ("ArxivJoint.partition", "ArxivBoundaryMark.defects",
                     "ArxivBox.Sparse.least_shell", "ArxivPattern.joint_pattern"):
            self.assertIn("Paper." + name, deps)

    def test_gap_and_overlap(self):
        for end in (439, 441):
            with self.subTest(end=end), self.assertRaisesRegex(ValueError, "coverage"):
                a.validate(self.changed("main\t436\t440", f"main\t436\t{end}"))

    def test_unmapped_lemma(self):
        with self.assertRaisesRegex(ValueError, "missing statement"):
            a.validate(self.changed("SM\t949\t955\tchecked", "SM\t949\t955\tcontext"))

    def test_wrong_proof(self):
        with self.assertRaisesRegex(ValueError, "primary proof"):
            a.validate(self.changed("Paper.ArxivDefect.fourth_root_joint",
                                    "Paper.RouteRectangles.fourth_root_joint"))

    def test_wrong_anchor(self):
        with self.assertRaisesRegex(ValueError, "missing .*main line 542"):
            a.validate(self.changed("Paper.ArxivDefect.fourth_root_hole",
                                    "Paper.RouteRectangles.fourth_root_hole"))

    def test_legacy_section_number(self):
        with self.assertRaisesRegex(ValueError, "reference to S9"):
            a.validate(self.changed("Forward reference to S9", "Forward reference to S11"))

    def test_changed_map(self):
        with self.assertRaisesRegex(ValueError, "changed since review"):
            a.validate(self.changed("Four layers", "Five layers"))

    def test_wrong_export(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            archive = root / "dummy.zip"
            with ZipFile(archive, "w") as z:
                for name in a.DIGESTS:
                    f = root / name
                    f.parent.mkdir(parents=True, exist_ok=True)
                    f.write_bytes(b"old manuscript")
                    z.writestr(name, f.read_bytes())
            for source in [root, archive]:
                with self.subTest(source=source), self.assertRaisesRegex(ValueError, "differs"):
                    a.validate(self.inputs, source)
            with warnings.catch_warnings(), ZipFile(archive, "a") as z:
                warnings.simplefilter("ignore", UserWarning)
                z.writestr(a.FILES["SM"], b"extra")
            with self.assertRaisesRegex(ValueError, "duplicate"):
                a.source_files(archive)
            archive.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "bad Overleaf"):
                a.source_files(archive)

    def test_environment_labels(self):
        from hashlib import sha256
        sm = [""] * a.LENGTHS["SM"]
        for first, last, label, _ in a.LEMMAS:
            env = "auxlemma" if label.startswith("aux:") else "lemma"
            sm[first-1] = r"\begin{" + env + r"}\label{" + label + "}"
            sm[last-1] = r"\end{" + env + "}"
        for number, line in enumerate([96, 238, 321, 1501, 1824, 1860, 1926, 2061, 2253], 1):
            label = {3: "sm:blocks", 9: "sm:explicit-depth"}.get(number, "other")
            sm[line-1] = r"\SMsection{Heading}{" + label + "}"
        sm[1498] = r"Section~\ref{sm:explicit-depth}"
        sm[319] = r"\begin{lemma}"
        sm[323] = r"% \begin{lemma}"

        def scan():
            data = {a.FILES["main"]: b"\n" * a.LENGTHS["main"],
                    a.FILES["SM"]: ("\n".join(sm) + "\n").encode()}
            with patch.object(a, "source_files", return_value=data), \
                    patch.object(a, "DIGESTS", {k: sha256(v).hexdigest() for k, v in data.items()}):
                a.check_source(Path("."), self.rows)

        scan()
        sm[2252] = r"\SMsection{Numerics}{sm:numerics}"
        with self.assertRaisesRegex(ValueError, "S9"):
            scan()
        sm[2252] = r"\SMsection{Depth}{sm:explicit-depth}"
        sm[1103] = r"\begin{lemma}\label{other}"
        with self.assertRaisesRegex(ValueError, "sm:defect"):
            scan()


class ReviewExportTests(unittest.TestCase):
    def setUp(self):
        self.name = "Paper.Ar.Q"
        self.row = manuscript.Claim("SM", 1, 1, "checked", "Claim", (self.name,), "Example")
        self.refs = {self.name: ["Paper.Ar", 2, 3]}
        self.db = {"symbols": ["Paper.Ar.T", "Paper.Ar.P"],
                   "lean": {self.name: ["Paper.Ar", 2, 3, "thm", "type", [0], [1]]},
                   "modules": {"Paper.Ar": ["Paper/Ar.lean", ["header", "first", "last"]]}}

    def test_shared_reference_and_direct_edges(self):
        data = list(arxiv_review.records([self.row, self.row], self.refs, self.db))
        self.assertEqual(len(data), 1)
        self.assertEqual(len(data[0]["references"]), 2)
        self.assertEqual(data[0]["lean"], "first\nlast")
        self.assertEqual(data[0]["type_dependencies"], ["Paper.Ar.T"])
        self.assertEqual(data[0]["other_proof_dependencies"], ["Paper.Ar.P"])

    def test_missing_or_stale_record(self):
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            list(arxiv_review.records([], self.refs, self.db))
        for position, value in [(1, 1), (2, 4), (3, "def"), (4, "")]:
            original = self.db["lean"][self.name][position]
            self.db["lean"][self.name][position] = value
            with self.subTest(position=position), self.assertRaisesRegex(ValueError, "invalid"):
                list(arxiv_review.records([self.row], self.refs, self.db))
            self.db["lean"][self.name][position] = original


if __name__ == "__main__":
    unittest.main()
