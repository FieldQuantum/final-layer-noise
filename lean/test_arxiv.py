"""Index tests use only local synthetic source data and the checked-in index."""
import hashlib
import io
import json
from contextlib import redirect_stderr, redirect_stdout
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch
from zipfile import ZipFile

import check_arxiv


class ReviewIndex(unittest.TestCase):
    def setUp(self):
        self.index = json.loads(check_arxiv.INDEX.read_text(encoding="utf-8"))

    def test_entry_points(self):
        positions = check_arxiv.validate(self.index)
        self.assertIn("Paper.SpecialRefined.refined", positions)
        self.assertIn("Paper.ArxivTwo.depolarizing", positions)

    def test_column_time_scope(self):
        rows = self.index["claims"]
        main = rows["thm:main2"]
        cost = rows["sm:eq:time"]
        self.assertEqual(main["scope"], "partial")
        self.assertIn("550", main["remaining"])
        self.assertEqual(cost["scope"], "proved")
        runtime = rows["eq:runtime"]
        self.assertEqual(runtime["scope"], "proved")
        for name in ("Paper.ColumnTime.oracle_bound", "Paper.ColumnTime.align_rate",
                     "Paper.ColumnTime.scale_rate", "Paper.ColumnTheorem.polynomial_time"):
            self.assertIn(name, runtime["checked"])
        self.assertIn("Paper.ColumnTheorem.polynomial_time", main["checked"])
        for name in ("Paper.ColumnContract.run_eq", "Paper.ColumnBitDraw.draw_spec",
                     "Paper.ColumnDP.execute_ops", "Paper.ColumnTime.per_seed",
                     "Paper.ColumnProgram.execute_spec", "Paper.ColumnTheorem.polynomial_time"):
            self.assertIn(name, cost["checked"])
        positions = check_arxiv.validate(self.index)
        self.assertRegex(positions["Paper.ColumnDP.execute_ops"], r"^Paper/ColumnDPCost\.lean:[0-9]+$")

    def test_missing_column_proof(self):
        self.index["claims"]["sm:eq:time"]["checked"] = []
        with self.assertRaisesRegex(ValueError, "Inconsistent proof status"):
            check_arxiv.validate(self.index)

    def test_weaker_status_cannot_be_relabelled(self):
        self.index["claims"]["thm:main2"]["scope"] = "proved"
        with self.assertRaisesRegex(ValueError, "Inconsistent proof status"):
            check_arxiv.validate(self.index)

    def test_unregistered_name(self):
        self.index["claims"]["eq:refined"]["checked"] = ["Paper.NoSuchStatement"]
        with self.assertRaisesRegex(ValueError, "unregistered"):
            check_arxiv.validate(self.index)

    def test_stale_record(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "stale.txt"
            path.write_text("Scanned 1 files. Lean source SHA256 stale\n")
            with self.assertRaisesRegex(ValueError, "Stale"):
                check_arxiv.check_log(path)

    def test_source_fingerprint_and_location(self):
        data = b"\\begin{theorem}[Example]\n\\label{example}\n"
        index = {"sha256": {"main.tex": hashlib.sha256(data).hexdigest()}, "claims": {}}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "snapshot.zip"
            with ZipFile(path, "w") as archive:
                archive.writestr("main.tex", data)
            with self.assertRaisesRegex(ValueError, "Unindexed"):
                check_arxiv.check_zip(index, path)
            index["claims"]["example"] = {"source": "main.tex", "line": 2}
            check_arxiv.check_zip(index, path)
            index["claims"]["example"]["line"] = 1
            with self.assertRaisesRegex(ValueError, "location"):
                check_arxiv.check_zip(index, path)
            with ZipFile(path, "w") as archive:
                archive.writestr("main.tex", data + b"% revision\n")
            with self.assertRaisesRegex(ValueError, "Manuscript changed"):
                check_arxiv.check_zip(index, path)

    def test_local_query_and_release_gate(self):
        output = io.StringIO()
        with patch("sys.argv", ["check_arxiv.py", "--claim", "eq:refined", "--require-full"]):
            with redirect_stdout(output), redirect_stderr(io.StringIO()):
                self.assertEqual(check_arxiv.main(), 2)
        result = json.loads(output.getvalue())
        self.assertEqual(result["scope"], "proved")
        self.assertFalse(result["zip_verified"])


if __name__ == "__main__":
    unittest.main()
