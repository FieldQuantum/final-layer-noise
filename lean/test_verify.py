"""Negative controls for the verifier. Run with lake env python3 -m unittest -v test_verify."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify


class SourceChecks(unittest.TestCase):
    def test_comments_and_strings(self):
        verify.inspect_source("Paper.Example", r'''/- /- sorry -/ axiom -/
            -- native_decide
            def msg := "a \" /- admit -/ \""
        ''')
        with self.assertRaisesRegex(ValueError, "forbidden token sorry"):
            verify.inspect_source("Paper.X", "/- /- -/ -/ theorem t : True := by sorry")

    def test_unterminated_input(self):
        for source in ('"ignored', '/- /- -/'):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, "Unterminated"):
                verify.inspect_source("Paper.X", source)

    def test_disallowed_code(self):
        for token in ("axiom", "opaque", "sorryAx", "admit", "unsafe", "partial", "run_cmd",
                      "native_decide", "implemented_by", "extern", "#guard_msgs", "#exit"):
            with self.subTest(token=token), self.assertRaisesRegex(ValueError, "forbidden"):
                verify.inspect_source("Paper.X", f"  {token} x")

    def test_options_are_scoped(self):
        verify.inspect_source("FinalLayer.Pauli", "set_option maxHeartbeats 1000000 in")
        for option in ("maxHeartbeats 0", "maxHeartbeats 1000000 in",
                       "warningAsError false", "linter.unusedVariables false"):
            with self.subTest(option=option), self.assertRaisesRegex(ValueError, "unexpected option"):
                verify.inspect_source("Paper.X", "set_option " + option)

    def test_repaired_budgets(self):
        small = "set_option maxHeartbeats 400000 in"
        large = "set_option maxHeartbeats 2000000 in"
        verify.inspect_source("Unconditional.RowSampler", small + "\n" + large)
        for source in (small + "\n" + small, "set_option maxHeartbeats 0 in",
                       "set_option maxHeartbeats 4000000 in", "set_option maxHeartbeats 2000000"):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, "unexpected option"):
                verify.inspect_source("Unconditional.RowSampler", source)

    def test_joint_inventory(self):
        sources, graph, _ = verify.inventory(["FinalLayer", "Paper", "Unconditional"])
        verify.legacy_check(sources)
        self.assertIn("Unconditional.MainTheorems", graph["Unconditional"])
        self.assertIn("Unconditional.RowSampler", graph["Unconditional.MainTheorems"])
        self.assertIn("FinalLayer.LayerInput", sources)
        self.assertIn("Unconditional.LayerInput", sources)

    def test_manifest_coverage(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            (base / "Paper").mkdir()
            (base / "Paper" / "X.lean").write_text("theorem t : True := True.intro")
            for text, error in [("", "unlisted"), ("import Paper.X\nimport Paper.X", "duplicate"),
                                ("import Paper.X\nimport Paper.Y", "missing")]:
                (base / "Paper.lean").write_text(text)
                with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                    verify.inventory(["Paper"], base)
            (base / "Paper.lean").write_text("import Paper.X")
            (base / "Paper" / "X.lean").write_text("import Missing")
            with self.assertRaisesRegex(ValueError, "unknown dependencies"):
                verify.inventory(["Paper"], base)

    def test_import_cycle(self):
        with tempfile.TemporaryDirectory() as folder, self.assertRaisesRegex(ValueError, "Cyclic"):
            verify.rebuild({"A": {"B"}, "B": {"A"}}, Path(folder), {}, 1)

    def test_missing_output_is_fatal(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(verify, "run", return_value=""):
            with self.assertRaisesRegex(ValueError, "missing object"):
                verify.rebuild({"FinalLayer": set()}, Path(folder), {}, 1)

    def test_baseline_detects_modified_file(self):
        sources = verify.inventory(["FinalLayer"])[0]
        verify.legacy_check(sources)
        sources["FinalLayer.Chain"] += b"\n"
        with self.assertRaisesRegex(ValueError, "Historical"):
            verify.legacy_check(sources)


class ReportChecks(unittest.TestCase):
    def test_exact_axiom_reports(self):
        a = "'a' depends on axioms: [Classical.choice, Quot.sound]\n"
        b = "'b' does not depend on any axioms\n"
        verify.check_reports(a + b, ["a", "b"])
        for output in ("", a, b + a, a + a, a + b + "extra", a.replace("Quot.sound", "sorryAx") + b):
            with self.subTest(output=output), self.assertRaises(ValueError):
                verify.check_reports(output, ["a", "b"])

    def test_replay_must_finish(self):
        output = ("2 modules, 24 constants, 9 theorem constants\n"
                  "Compiler helpers excluded from replay: 5\n"
                  "Axioms: #[Quot.sound, Classical.choice, propext]\n"
                  "Kernel replay passed for 24 constants\n")
        verify.check_replay(output, 2, 0)
        for mutation in ("", output[:-8], output.replace("for 24", "for 23"),
                         output.replace("2 modules", "3 modules"), output.replace("propext", "bad")):
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                verify.check_replay(mutation, 2, 0)


class KernelChecks(unittest.TestCase):
    """Bypass the source scanner to test the independent object-level checks."""

    def replay_fixture(self, source, siblings=None):
        with tempfile.TemporaryDirectory() as folder:
            env = dict(os.environ, LEAN_PATH=folder)
            modules = {**(siblings or {}), "FinalLayer": source}
            for name, text in modules.items():
                fixture = Path(folder) / verify.source_path(name)
                fixture.parent.mkdir(exist_ok=True)
                fixture.write_text(text, encoding="utf-8")
                compiled = subprocess.run(
                    ["lean", "-R", folder, "-o", str(fixture.with_suffix(".olean")), str(fixture)],
                    env=env, cwd=verify.ROOT, text=True, capture_output=True)
                self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", "audit/Replay.lean", *modules],
                env=env, cwd=verify.ROOT, text=True, capture_output=True)
            return result.returncode, result.stdout + result.stderr

    def test_isolated_replay(self):
        code, log = self.replay_fixture("private theorem witness : True := True.intro\n")
        self.assertEqual(code, 0, log)
        self.assertIn("Kernel replay passed", log)

    def test_sibling_theorems_must_match_including_proof(self):
        root = "import FinalLayer.A\nimport FinalLayer.B\n"
        source = "theorem shared : True := True.intro\n"
        siblings = {"FinalLayer.A": source, "FinalLayer.B": source}
        code, log = self.replay_fixture(root, siblings)
        self.assertEqual(code, 0, log)
        self.assertIn("3 modules, 1 constants, 1 theorem constants", log)
        siblings["FinalLayer.B"] = "theorem shared : True := (fun h : True => h) True.intro\n"
        code, log = self.replay_fixture(root, siblings)
        self.assertNotEqual(code, 0, log)
        self.assertIn("Conflicting project declarations: shared", log)

    def test_private_unused_axiom_rejected(self):
        code, log = self.replay_fixture("private axiom hidden : False\ntheorem ok : True := True.intro\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Project axiom", log)

    def test_private_unused_placeholder_rejected(self):
        code, log = self.replay_fixture("private theorem unfinished : False := by sorry\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Unexpected axiom: sorryAx", log)


if __name__ == "__main__":
    unittest.main()
