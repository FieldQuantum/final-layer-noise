"""Offline full-map review tests. No Lean toolchain or manuscript export is needed."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import arxiv_full_review as review
import manuscript


class FullReviewTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "review.jsonl"
        self.name = "Paper.Example.live"
        self.rows = [
            manuscript.Claim("main", 1, 2, "context", "Model", (), "Example with no theorem"),
            manuscript.Claim("main", 3, 4, "checked", "Sampling", (self.name,), "Uniform ε"),
            manuscript.Claim("SM", 1, 2, "derived", "Repair", (self.name,), "Include the endpoint"),
        ]
        self.refs = {self.name: ["Paper.Example", 2, 3]}
        self.db = {
            "symbols": ["Paper.Example.T", "Paper.Example.h"],
            "lean": {self.name: ["Paper.Example", 2, 3, "thm", "∀ x : T, x = x", [0], [1]],
                     "Paper.Example.T": ["Paper.Aux", 1, 1, "def", "", [], []],
                     "Paper.Example.h": ["Paper.Aux", 2, 2, "thm", "", [], []]},
            "modules": {"Paper.Example": ["Paper/Example.lean", ["namespace", "theorem live", "  := h"]],
                        "Paper.Aux": ["Paper/Aux.lean", ["def T", "theorem h"]]},
        }
        self.private = "private TeX input"
        self.full = SimpleNamespace(
            TABLE="map.tsv", FILES={"main": "main.tex", "SM": "SM.tex"},
            DIGESTS={"main.tex": sha256(self.private.encode()).hexdigest()},
            LENGTHS={"main": 4, "SM": 2}, SECTIONS=[(1, "sm:model")], DEMONSTRATIONS=[],
            ENVIRONMENTS=[("main", 3, 4, "theorem", "thm:main2", (self.name,))],
            read_inputs=lambda: {"map.tsv": b"ranges"},
            validate=lambda inputs, source: self.rows,
            resolve=lambda rows, run, env: self.refs,
        )

    def export(self, source=None):
        with patch.dict(sys.modules, {"arxiv_full": self.full}), \
                patch("proof_browser.inspect", return_value=self.db) as inspect, \
                patch.object(self.full, "validate", wraps=self.full.validate) as validate:
            meta = review.write_index(self.path, review.review_records(source))
            inspect.assert_called_once_with(self.refs)
            validate.assert_called_once_with({"map.tsv": b"ranges"}, source)
        return meta

    def test_offline_source_and_exact_theorem(self):
        meta = self.export()
        self.assertFalse(meta["export_checked"])
        self.assertEqual(meta["map_sha256"], sha256(b"ranges").hexdigest())
        self.assertEqual(meta["status_counts"], {"context": 1, "checked": 1, "derived": 1})
        index = review.read_index(self.path)
        context = review.query(index, line="main:2")
        self.assertEqual(context["theorems"], [])
        self.assertEqual(context["ranges"][0]["note"], "Example with no theorem")
        main = review.query(index, line="main:3")
        self.assertEqual(review.query(index, label="thm:main2"), main)
        self.assertEqual(main["statements"][0]["primary"], [self.name])
        self.assertEqual(review.query(index, line="SM:2")["ranges"][0]["status"], "derived")
        proof = main["theorems"][0]
        self.assertEqual(len(proof["references"]), 2)
        self.assertEqual(proof["type"], "∀ x : T, x = x")
        self.assertEqual(proof["lean"], "theorem live\n  := h")
        self.assertEqual(proof["excerpt_sha256"], sha256(proof["lean"].encode()).hexdigest())
        self.assertEqual(proof["type_dependencies"], ["Paper.Example.T"])
        self.assertEqual(proof["other_proof_dependencies"], ["Paper.Example.h"])
        self.assertEqual(proof["dependency_sources"]["Paper.Example.h"],
                         dict(file="Paper/Aux.lean", start=2, end=2, kind="thm"))
        self.assertEqual(proof["dependency_sources"]["Paper.Example.T"]["kind"], "def")

    def test_stale_dependency(self):
        self.db["lean"]["Paper.Example.h"][2] = 3
        with self.assertRaisesRegex(ValueError, "dependency location"):
            self.export()
        self.assertFalse(self.path.exists())

    def test_source_match_is_explicit_and_no_private_payload(self):
        source = self.path.parent / "private-draft.tex"
        source.write_text(self.private, encoding="utf-8")
        self.export(source)
        text = self.path.read_text(encoding="utf-8")
        self.assertNotIn(self.private, text)
        self.assertNotIn(str(source), text)
        self.assertTrue(review.read_index(self.path)[0]["export_checked"])

    def test_offline_cli_uses_no_lean(self):
        self.export()
        buf = StringIO()
        with redirect_stdout(buf), patch("subprocess.run", side_effect=AssertionError):
            review.main(["--index", str(self.path), "--theorem", self.name])
        selected = json.loads(buf.getvalue())
        self.assertEqual(len(selected["ranges"]), 2)
        self.assertEqual(len(selected["theorems"]), 1)
        index = review.read_index(self.path)
        for line in (2, 3):
            self.assertEqual(review.query(index, file="lean/Paper/Example.lean", lean_line=line), selected)
        self.assertEqual(review.query(index, file="Paper/Example.lean"), selected)

    def test_compact_query_and_statement_primary_proof(self):
        self.export()
        meta, rows, proofs = review.read_index(self.path)
        self.assertEqual(meta["sections"], [dict(source="SM", number=1, start=1, label="sm:model")])
        # Simulate a statement split into segments with separate references.
        # Only the final line cites the primary result.
        extra = "Paper.Example.bound"
        proofs[extra] = {**proofs[self.name], "name": extra}
        rows[1:2] = [{**rows[1], "end": 3, "names": [extra]}, {**rows[1], "start": 4}]
        answer = review.query((meta, rows, proofs), line="main:3", compact=True)
        self.assertEqual([p["name"] for p in answer["theorems"]], [extra, self.name])
        self.assertEqual(set(answer["theorems"][0]), {"name", "file", "start", "end", "type"})

    def test_bad_queries(self):
        self.export()
        index = review.read_index(self.path)
        for args in ({}, {"line": "main:0"}, {"line": "main:99"}, {"theorem": "live"},
                     {"line": "SM:1", "file": "Paper/Example.lean"}, {"label": "other"},
                     {"file": "Paper/Example.lean", "lean_line": 1},
                     {"line": "main:1", "lean_line": 2}):
            with self.subTest(args=args), self.assertRaises(ValueError):
                review.query(index, **args)

    def test_no_overwrite_or_partial_file_on_resolution_error(self):
        self.db["lean"][self.name][2] = 2
        with self.assertRaisesRegex(ValueError, "invalid Lean record"):
            self.export()
        self.assertFalse(self.path.exists())
        self.path.write_bytes(b"preserve")
        with self.assertRaisesRegex(ValueError, "new .jsonl"):
            review.write_index(self.path, ())
        self.assertEqual(self.path.read_bytes(), b"preserve")

    def test_checksum_and_completeness(self):
        self.export()
        good = self.path.read_bytes()
        for bad in (good.replace(b"Uniform", b"Different"), good.replace(b"false", b"true"),
                    good + b"\n", b"\n".join(good.splitlines()[:-1])):
            self.path.write_bytes(bad)
            with self.assertRaises(ValueError):
                review.read_index(self.path)

    def test_wrong_format(self):
        for bad in (b"[]", b"{}", b'{"record":"manifest","schema":"incorrect"}'):
            self.path.write_bytes(bad)
            with self.assertRaisesRegex(ValueError, "unknown review format"):
                review.read_index(self.path)

    def test_inconsistent_inventory_even_with_updated_checksum(self):
        self.export()
        data = [json.loads(r) for r in self.path.read_bytes().splitlines()]
        for bad in (data[:-2], data[:-1] + [data[-2]]):
            other = self.path.with_name(f"invalid-{len(bad)}.jsonl")
            review.write_index(other, bad)
            with self.assertRaises(ValueError):
                review.read_index(other)


if __name__ == "__main__":
    unittest.main()
