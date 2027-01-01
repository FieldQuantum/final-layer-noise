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
import proof_index as browser
import proof_paths as paths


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
            LENGTHS={"main": 4, "SM": 2}, SECTIONS=[(1, "sm:model")], DEMONSTRATIONS=[], PROOF_LINKS=[],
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

    def test_explicit_proof_includes_statement_and_steps_only(self):
        self.full.LENGTHS["SM"] = 7
        self.full.ENVIRONMENTS.append(("SM", 1, 2, "lemma", "aux:example", (self.name,)))
        self.full.PROOF_LINKS = [(4, 7, "aux:example", self.name, self.name)]
        self.rows += [
            manuscript.Claim("SM", 3, 3, "context", "Other paragraph", (), "Ignored"),
            manuscript.Claim("SM", 4, 7, "checked", "Argument", (self.name,), "Calculation"),
        ]
        self.export()
        index = review.read_index(self.path)
        answer = review.query(index, proof="aux:example", compact=True)
        self.assertEqual([r["start"] for r in answer["ranges"]], [1, 4])
        self.assertEqual([s["label"] for s in answer["statements"]], ["aux:example"])
        self.assertEqual(len(review.query(index, label="aux:example")["ranges"]), 1)
        with self.assertRaisesRegex(ValueError, "no unique explicit proof"):
            review.query(index, proof="thm:main2")
        with self.assertRaises(ValueError):
            review.query(index, label="aux:example", proof="aux:example")
        with redirect_stdout(StringIO()) as out:
            review.main(["--index", str(self.path), "--proof", "aux:example", "--compact"])
        self.assertEqual(json.loads(out.getvalue()), answer)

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

    def test_follow_definition_without_lean(self):
        self.db["symbols"].append("Paper.Example.U")
        self.db["lean"]["Paper.Example.U"] = ["Paper.Aux", 3, 3, "type", "", [], [0]]
        self.db["modules"]["Paper.Aux"][1].append("structure U")
        self.db["lean"]["Paper.Example.T"][6] = [2]
        self.export()
        index = review.read_index(self.path)
        self.assertEqual(index[0]["definition_count"], 2)
        first = review.query(index, label="thm:main2", expand_types=True)
        self.assertEqual([d["lean"] for d in first["definitions"]], ["def T"])
        self.assertNotIn("definitions", first["manifest"])
        buf = StringIO()
        with redirect_stdout(buf), patch("subprocess.run", side_effect=AssertionError):
            review.main(["--index", str(self.path), "--definition", "Paper.Example.T", "--expand-types"])
        self.assertEqual([d["lean"] for d in json.loads(buf.getvalue())["definitions"]],
                         ["def T", "structure U"])
        with self.assertRaisesRegex(ValueError, "no matching definition"):
            review.query(index, definition="Paper.Example.h")
        with self.assertRaisesRegex(ValueError, "compact"):
            review.query(index, definition="Paper.Example.T", compact=True)

    def test_legacy_without_definitions(self):
        self.export()
        data = [json.loads(r) for r in self.path.read_bytes().splitlines()]
        data[0]["schema"] = review.LEGACY
        data[0].pop("definition_count")
        old = self.path.with_name("older.jsonl")
        review.write_index(old, (r for r in data[:-1] if r["record"] != "definition"))
        index = review.read_index(old)
        self.assertEqual(review.query(index, label="thm:main2")["theorems"][0]["name"], self.name)
        with self.assertRaisesRegex(ValueError, "v2 export"):
            review.query(index, label="thm:main2", expand_types=True)

    def test_stale_definition_after_resigning(self):
        self.export()
        data = [json.loads(r) for r in self.path.read_bytes().splitlines()[:-1]]
        for key, value in [("lean", "def Q"), ("start", 2), ("definitions", ["Paper.Missing"])]:
            rows = [dict(d, **{key: value}) if d["record"] == "definition" else d for d in data]
            other = self.path.with_name(f"invalid-{key}.jsonl")
            review.write_index(other, rows)
            with self.subTest(key=key), self.assertRaises(ValueError):
                review.read_index(other)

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


class ProofPathTests(unittest.TestCase):
    """Inspect saved declaration references independently of Lean and mathlib."""

    def setUp(self):
        self.meta = {"schema": paths.SCHEMA, "modules": {"Paper.X": "Paper/X.lean", "Paper": "Paper.lean"},
                     "checks": {"t": ["v", "external"]}, "source_sha256": "1" * 64}
        self.rows = [
            ["Paper.X"],
            ["t", "Paper.X", "theorem", 7, ["TypeOnly"], ["h", "u", "d"], []],
            ["h", "Paper.X", "theorem", None, [], ["t", "u"], []],
            ["u", "Paper.X", "def", 6, [], ["v", "external"], []],
            ["v", "Paper.X", "theorem", 2, [], [], []],
            ["d", "Paper.X", "inductive", 4, [], [], ["ctor"]],
            ["ctor", "Paper.X", "constructor", 4, ["d"], [], []],
            ["Paper"],
        ]
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.index = Path(folder.name) / "paths.jsonl.gz"
        self.save()

    def save(self):
        raw = b"".join(json.dumps(row).encode() + b"\n" for row in self.rows)
        self.index.write_bytes(paths.encode(self.meta, raw))

    def test_shortest_body_paths_and_imported_endpoint(self):
        meta, graph = paths.read_index(self.index)
        routes = list(paths.checked_routes(meta, graph))
        self.assertEqual([[r["name"] for r in path] for path in routes],
                         [["t", "u", "v"], ["t", "u", "external"]])
        self.assertEqual(routes[1][-1]["kind"], "external")
        self.assertEqual(paths.summary(meta, graph)["max_steps"], 2)
        with self.assertRaisesRegex(ValueError, "unknown project declaration"):
            paths.search(graph, "external", ["t"])

    def test_type_and_constructor_are_opt_in(self):
        meta, graph = paths.read_index(self.index)
        for name, edge in [("TypeOnly", "type"), ("ctor", "constructor")]:
            with self.assertRaisesRegex(ValueError, "no matching path"):
                paths.search(graph, "t", [name])
            tree = paths.search(graph, "t", [name], types=True)
            self.assertEqual(paths.route(meta, graph, tree, name)[-1]["via"], edge)
        meta["checks"]["t"] = ["TypeOnly"]
        with self.assertRaisesRegex(ValueError, "no matching path"):
            paths.summary(meta, graph)

    def test_replay_mismatch(self):
        meta, graph = paths.read_index(self.index)
        stats = paths.summary(meta, graph)
        text = ("Scanned 2 files. Lean source SHA256 " + "1"*64 + "\n"
                "2 modules, 6 constants, 3 theorem constants\n"
                "Dependency check: t uses #[v, external]\n"
                "Kernel replay passed for 6 constants\n")
        paths.compare_log(meta, stats, text)
        for fragment in ("Scanned 2", "3 theorem", "v, external", "passed for 6"):
            with self.assertRaisesRegex(ValueError, "disagree"):
                paths.compare_log(meta, stats, text.replace(fragment, ""))

    def test_invalid_graph_and_recomputed_checksum(self):
        for bad in (["Paper"], self.rows[1], ["bad", "Paper", "theorem", -1, [], [], []],
                    ["bad", "Paper.X", "def", 1, [], ["t"], []],
                    ["bad", "Paper", "theorem", None, [], ["t", "t"], []]):
            self.rows.append(bad)
            self.save()
            with self.assertRaises(ValueError):
                paths.read_index(self.index)
            self.rows.pop()
        self.rows.pop()
        self.save()
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            paths.read_index(self.index)

    def test_checksum_and_no_partial_output(self):
        data = paths.gzip.decompress(self.index.read_bytes())
        self.assertTrue(all(json.loads(x) for x in data.splitlines()))
        self.index.write_bytes(paths.gzip.compress(data.replace(b"Paper/X.lean", b"other.lean")))
        with self.assertRaisesRegex(ValueError, "checksum"):
            paths.read_index(self.index)
        with self.assertRaises(FileExistsError):
            paths.export(self.index)

    def test_cli_why_and_all_routes(self):
        for args, size in [(["--why", "t", "v"], 3), (["--routes"], 2)]:
            out = StringIO()
            with redirect_stdout(out):
                self.assertEqual(paths.main(["--index", str(self.index), *args]), 0)
            if args[0] == "--why":
                self.assertEqual(len(json.loads(out.getvalue())), size)
            else:
                self.assertEqual(len(out.getvalue().splitlines()), size)


class OfflineBrowserTests(unittest.TestCase):
    def test_titles_match_pinned_statements(self):
        names = browser.titles((browser.ROOT / "ARXIV.md").read_text(encoding="utf-8"))
        expected = {e[4] for e in browser.arxiv_full.ENVIRONMENTS}
        self.assertEqual(set(names), expected)
        with self.assertRaisesRegex(ValueError, "duplicate label"):
            browser.titles("| SM 1–3 | A | `x` | proof |\n" * 2)

    def test_offline_json_and_template(self):
        raw = "</script><div>&</div>@@SHORT@@"
        data = dict(revision="a"*40, rows=[], proofs={"abc": raw}, statements=[],
                    routes={"foo": [1]}, demonstrations=[])
        meta = dict(source_lengths=dict(main=652, SM=3199), status_counts={"derived": 7},
                    definition_count=0, export_checked=False)
        template = browser.TEMPLATE.read_text(encoding="utf-8")
        html = browser.render(template, data, meta)
        self.assertEqual(html.count("</script>"), 2)
        self.assertNotIn("</script><div>", html)
        self.assertIn("本次仅核对索引", html)
        payload = html.split('id="source" type="application/json">', 1)[1].split("</script>", 1)[0]
        self.assertEqual(json.loads(payload), data)
        with self.assertRaisesRegex(ValueError, "template"):
            browser.render(template + "@@DATA@@", data, meta)

    def test_rejects_wrong_revision_before_git(self):
        with self.assertRaisesRegex(ValueError, "commit ID"):
            browser.git_revision("HEAD~1")


if __name__ == "__main__":
    unittest.main()
