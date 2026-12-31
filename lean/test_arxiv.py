"""Offline checks for the seeded sampler. No Git history or user ZIP is required."""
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
        self.assertIn("Paper.Seeded.SpecialRefined.refined", positions)
        self.assertIn("Paper.Seeded.ArxivTwo.depolarizing", positions)
        self.assertEqual(len(positions), 92)
        self.assertTrue(all(path.startswith("Paper/Seeded/") for path in positions.values()))

    def test_different_proof_cannot_close_a_historical_claim(self):
        self.index["claims"]["thm:main2"]["checked"] = ["Paper.ArxivResults.complete"]
        with self.assertRaisesRegex(ValueError, "another proof"):
            check_arxiv.validate(self.index)

    def test_different_commit(self):
        self.index["proof_commit"] = "2e69d38"
        with self.assertRaisesRegex(ValueError, "historical seeded sampler"):
            check_arxiv.validate(self.index)

    def test_historical_projection(self):
        files = check_arxiv.historical_modules(check_arxiv.ROOT)
        self.assertEqual(len(files), 205)
        self.assertEqual(check_arxiv.fingerprint(files), check_arxiv.HISTORICAL_MODULES_SHA256)
        self.assertIn(b"namespace Paper.ColumnTheorem", files["Paper/ColumnTheorem.lean"])
        self.assertNotIn("Paper/ArxivResults.lean", files)
        current = check_arxiv.ROOT / "Paper/Seeded/SwapScheduleConcrete.lean"
        self.assertIn(b"simp only [grow, newSite]", current.read_bytes())
        self.assertIn(b"unfold grow newSite", files["Paper/SwapScheduleConcrete.lean"])

    def test_trace_requires_a_theorem_and_matching_source(self):
        name = "Paper.Seeded.ColumnTheorem.polynomial_time"
        positions = {name: "Paper/Seeded/ColumnTheorem.lean:57"}
        record = {"name": name, "module": "Paper.Seeded.ColumnTheorem", "start": 57, "is_theorem": True}
        with patch.object(check_arxiv.subprocess, "run") as run:
            result = run.return_value
            result.returncode, result.stderr = 0, ""
            result.stdout = json.dumps(record)
            self.assertEqual(check_arxiv.trace([name], positions)[0]["location"], positions[name])
            result.stdout = json.dumps(dict(record, is_theorem=False))
            with self.assertRaisesRegex(ValueError, "Expected a theorem"):
                check_arxiv.trace([name], positions)
            result.stdout = json.dumps(dict(record, start=1))
            with self.assertRaisesRegex(ValueError, "location mismatch"):
                check_arxiv.trace([name], positions)

    def test_column_time_scope(self):
        rows = self.index["claims"]
        main = rows["thm:main2"]
        cost = rows["sm:eq:time"]
        self.assertEqual(main["scope"], "partial")
        self.assertIn("550", main["remaining"])
        self.assertEqual(cost["scope"], "proved")
        runtime = rows["eq:runtime"]
        self.assertEqual(runtime["scope"], "proved")
        for name in ("Paper.Seeded.ColumnTime.oracle_bound", "Paper.Seeded.ColumnTime.align_rate",
                     "Paper.Seeded.ColumnTime.scale_rate", "Paper.Seeded.ColumnTheorem.polynomial_time"):
            self.assertIn(name, runtime["checked"])
        self.assertIn("Paper.Seeded.ColumnTheorem.polynomial_time", main["checked"])
        for name in ("Paper.Seeded.ColumnContract.run_eq", "Paper.Seeded.ColumnBitDraw.draw_spec",
                     "Paper.Seeded.ColumnDP.execute_ops", "Paper.Seeded.ColumnTime.per_seed",
                     "Paper.Seeded.ColumnProgram.execute_spec", "Paper.Seeded.ColumnTheorem.polynomial_time"):
            self.assertIn(name, cost["checked"])
        positions = check_arxiv.validate(self.index)
        self.assertRegex(positions["Paper.Seeded.ColumnDP.execute_ops"], r"^Paper/Seeded/ColumnDPCost\.lean:[0-9]+$")

    def test_missing_column_proof(self):
        self.index["claims"]["sm:eq:time"]["checked"] = []
        with self.assertRaisesRegex(ValueError, "Inconsistent proof status"):
            check_arxiv.validate(self.index)

    def test_weaker_status_cannot_be_relabelled(self):
        self.index["claims"]["thm:main2"]["scope"] = "proved"
        with self.assertRaisesRegex(ValueError, "Inconsistent proof status"):
            check_arxiv.validate(self.index)

    def test_unregistered_name(self):
        self.index["claims"]["eq:refined"]["checked"] = ["Paper.Seeded.NoSuchStatement"]
        with self.assertRaisesRegex(ValueError, "unregistered"):
            check_arxiv.validate(self.index)

    def test_stale_record(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "stale.txt"
            path.write_text("Scanned 1 files. Lean source SHA256 stale\n")
            with self.assertRaisesRegex(ValueError, "Stale"):
                check_arxiv.check_log(path)

    def test_historical_report_is_independent_of_the_default_log(self):
        data = b"synthetic historical report"
        digest = hashlib.sha256(data).hexdigest()
        with patch.object(check_arxiv, "HISTORICAL_LOG_SHA256", digest), \
                patch.object(check_arxiv.subprocess, "run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = data
            check_arxiv.check_log()
            self.assertIn(check_arxiv.HISTORICAL_COMMIT + ":lean/paper_verification.txt",
                          run.call_args.args[0])
            with patch.object(check_arxiv, "historical_modules", return_value={}):
                with self.assertRaisesRegex(ValueError, "sources have changed"):
                    check_arxiv.check_log()
            run.return_value.returncode = 1
            with self.assertRaisesRegex(ValueError, "unavailable"):
                check_arxiv.check_log()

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
        self.assertFalse(result["historical_log_checked"])
        self.assertEqual(result["proof_commit"], check_arxiv.HISTORICAL_COMMIT)


if __name__ == "__main__":
    unittest.main()
