"""Negative controls for the verifier. Run with lake env python3 -m unittest -v test_verify."""
from __future__ import annotations

import os
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify
import verify_paper


class SourceChecks(unittest.TestCase):
    def test_arxiv_controls_and_proof_paths(self):
        import arxiv_full
        config = verify.controls(True)
        self.assertTrue(arxiv_full.read_inputs().items() <= config.items())
        self.assertTrue({n for *_, names in arxiv_full.ENVIRONMENTS for n in names}
                        <= set(verify_paper.HEADLINE_THEOREMS))
        text = config["audit/Replay.lean"].decode()
        body = text.split("private def checkArxivFull ", 1)[1].split("private def ", 1)[0]
        calls = re.findall(r"checkPath env `([\w.]+)\s+#\[([^\]]+)\]", body)
        expected = [(root, tuple(re.findall(r"`([\w.]+)", names))) for root, names in calls]
        self.assertTrue(expected)
        self.assertIn("Paper.UniformAccuracy.theorem_two", dict(expected))
        paths = list(verify_paper.PATHS.items())
        start = paths.index(expected[0])
        self.assertEqual(paths[start:start + len(expected)], expected)
        self.assertTrue(set(dict(expected)) <= set(verify_paper.HEADLINE_THEOREMS))
        self.assertIn("checkArxivFull env", text.split("def main (args", 1)[1])

    def test_arxiv_statements_and_release_paths(self):
        import arxiv_full
        config = verify.controls(True)
        self.assertIn("ArxivStatements.lean", verify.CONTRACTS)
        self.assertTrue({"audit/DepthCheck.lean", "audit/ReleaseSmoke.lean"} <= config.keys())
        specs = config["audit/ArxivStatements.lean"].decode()
        arxiv_full.check_contracts(specs, verify_paper.PATHS)
        first = "@Paper.NewBasic.theorem_one"
        for broken in (specs.replace(first, "-- " + first), specs.replace(first, "@Other.proof"),
                       specs + "\n  " + first + "\n", specs.replace("example :", "example  :", 1)):
            with self.assertRaisesRegex(ValueError, "arXiv statement check"):
                arxiv_full.check_contracts(broken, verify_paper.PATHS)
        with self.assertRaisesRegex(ValueError, "missing arXiv proof path"):
            arxiv_full.check_contracts(specs, {**verify_paper.PATHS, first[1:]: ()})
        replay = config["audit/Replay.lean"].decode()
        body = replay.split("private def checkRelease ", 1)[1].split("private def ", 1)[0]
        calls = re.findall(r"checkPath env `([\w.]+)\s+#\[([^\]]+)\]", body)
        expected = [(root, tuple(re.findall(r"`([\w.]+)", names))) for root, names in calls]
        self.assertIn("Paper.ReleaseUniform.theorem_two", dict(expected))
        self.assertIn("Paper.ReleaseRates.abstract_rates", dict(expected))
        self.assertIn("Paper.ReleaseReference.draw_eq", dict(expected))
        self.assertIn("Paper.ReleaseEncoding.Sampling.charges", dict(expected))
        self.assertIn("Paper.ReleaseRectangular.domain_iff", dict(expected))
        self.assertIn("Paper.ReleaseMaskCharge.certified", dict(expected))
        self.assertIn("Paper.ReleasePauliSpectrum.multiplicities", dict(expected))
        self.assertIn("Paper.ReleaseInterference.draw", dict(expected))
        self.assertIn("Paper.ReleaseReaderCharge.event_cost", dict(expected))
        paths = list(verify_paper.PATHS.items())
        start = paths.index(expected[0])
        self.assertEqual(paths[start:start + len(expected)], expected)
        self.assertTrue(set(dict(expected)) <= set(verify_paper.HEADLINE_THEOREMS))
        self.assertEqual(replay.count("checkRelease env"), 2)

    def test_seeded_proof_paths(self):
        config = verify.controls(True)
        self.assertTrue({"audit/arxiv.json", "audit/Trace.lean", "audit/ColumnSmoke.lean",
                         "check_arxiv.py"} <= config.keys())
        text = config["audit/Replay.lean"].decode()
        body, main = text.split("private def checkSeeded ", 1)[1].split("def main (args", 1)
        calls = re.findall(r"checkPath env `([\w.]+)\s+#\[([^\]]+)\]", body)
        actual = [(root, tuple(re.findall(r"`([\w.]+)", names))) for root, names in calls]
        expected = [(k, v) for k, v in verify_paper.PATHS.items()
                    if k.startswith(("Paper.Seeded.", "Paper.SeededBridge."))]
        self.assertEqual(actual, expected)
        roots = set(dict(expected))
        self.assertTrue({"Paper.Seeded.ColumnTheorem.polynomial_time",
                         "Paper.SeededBridge.readout_eq", "Paper.SeededBridge.inputs_eq"} <= roots)
        self.assertTrue(roots <= set(verify_paper.HEADLINE_THEOREMS))
        self.assertIn("checkSeeded env", main)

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
                      "native_decide", "implemented_by", "extern", "#guard_msgs", "#exit",
                      "run_meta", "elab_rules", "macro_rules", "builtin_initialize"):
            with self.subTest(token=token), self.assertRaisesRegex(ValueError, "forbidden"):
                verify.inspect_source("Paper.X", f"  {token} x")

    def test_diagnostics_and_hidden_imports(self):
        verify.inspect_source("FinalLayer", "#print axioms FinalLayer.foo")
        verify.inspect_source(verify.BAND, "#print axioms band_comparison")
        for line in ("#check True", "#print axioms Paper.ok", "prelude import Unexpected"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                verify.inspect_source("Paper.X", line)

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
        sources, graph, _ = verify.inventory(["FinalLayer", verify.BAND, "Paper", "Unconditional"])
        verify.legacy_check(sources)
        self.assertIn("Unconditional.MainTheorems", graph["Unconditional"])
        self.assertIn("Unconditional.RowSampler", graph["Unconditional.MainTheorems"])
        self.assertIn("FinalLayer.LayerInput", sources)
        self.assertIn("Unconditional.LayerInput", sources)

        # Keep the two gate-numbering conventions separate outside the bridge.
        seeded = {name for name in graph if name.startswith("Paper.Seeded.")}
        self.assertIn("Paper.Seeded.ColumnTheorem", seeded)
        self.assertTrue(seeded | {"Paper.SeededBridge"} <= graph["Paper"])
        shared = {d for name in seeded for d in graph[name] if d.startswith("Paper.")} - seeded
        self.assertEqual(shared, {"Paper.FixedInterfaces", "Paper.HaarMeasure"})
        users = {name for name, deps in graph.items() if deps & seeded} - seeded
        self.assertEqual(users, {"Paper", "Paper.SeededBridge"})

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

    def test_band_is_a_project_dependency(self):
        sources, graph, _ = verify.inventory(["FinalLayer", verify.BAND, "Paper", "Unconditional"])
        verify.check_coverage(sources)
        self.assertIn(verify.BAND, graph["Paper.LossCount"])
        self.assertTrue(graph[verify.BAND] >= {"FinalLayer.Finite", "FinalLayer.Masks"})
        del sources["Paper.SpecialUnitary"]
        with self.assertRaisesRegex(ValueError, "Unaccounted"):
            verify.check_coverage(sources)

    def test_band_reports_are_complete(self):
        output = "".join(f"'{name}' does not depend on any axioms\n" for name in verify.BAND_REPORTS)
        verify.check_reports(output, verify.BAND_REPORTS)
        with self.assertRaisesRegex(ValueError, "Missing"):
            verify.check_reports(output.split("\n", 1)[1], verify.BAND_REPORTS)

    def test_new_repository_proof_is_not_silently_skipped(self):
        # A downloaded source archive need not have .git. Exercise both
        # paths on a small fixture, independently of the enclosing checkout.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve() / "lean"
            audit = root / "audit"
            audit.mkdir(parents=True)
            for name in ("Replay.lean", *verify.AUDIT_SOURCES):
                (audit / name).touch()
            band = root / verify.BAND_DIR / verify.source_path(verify.BAND)
            band.parent.mkdir(parents=True)
            band.touch()
            with patch.object(verify, "run", return_value="notes/Future.lean\0") as git:
                verify.check_coverage({verify.BAND}, root)
                git.assert_not_called()
                (root.parent / ".git").mkdir()
                with self.assertRaisesRegex(ValueError, "Future"):
                    verify.check_coverage({verify.BAND}, root)
                git.assert_called_once()


class ReportChecks(unittest.TestCase):
    def test_exact_axiom_reports(self):
        a = "'a' depends on axioms: [Classical.choice, Quot.sound]\n"
        b = "'b' does not depend on any axioms\n"
        verify.check_reports(a + b, ["a", "b"])
        for output in ("", a, b + a, a + a, a + b + "extra", a.replace("Quot.sound", "sorryAx") + b):
            with self.subTest(output=output), self.assertRaises(ValueError):
                verify.check_reports(output, ["a", "b"])

    def test_wrapped_axiom_list(self):
        name = "Paper.Seeded.LocalEstimateConcrete.concrete_two_point_estimate"
        report = f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        verify.check_reports(report, [name])
        for bad in (report.replace("Classical.choice", "sorryAx"),
                    report.replace("Quot.sound", "Quot.sound,\n hidden"),
                    report.replace("propext,", "propext"), report + " extra\n"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify.check_reports(bad, [name])

    def test_replay_must_finish(self):
        output = ("2 modules, 24 constants, 9 theorem constants\n"
                  "Compiler helpers excluded from replay: 5\n"
                  "Identical shared equational theorem records: 0\n"
                  "Axioms: #[Quot.sound, Classical.choice, propext]\n"
                  "Kernel replay passed for 24 constants\n")
        verify.check_replay(output, 2)
        for mutation in ("", output[:-8], output.replace("for 24", "for 23"),
                         output.replace("2 modules", "3 modules"), output.replace("propext", "bad")):
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                verify.check_replay(mutation, 2)

    def test_replay_checks_named_paths(self):
        paths = verify_paper.PATHS
        roots = list(paths)
        self.assertTrue(all(v and len(v) == len(set(v)) for v in paths.values()))
        self.assertTrue(paths.keys() <= set(verify_paper.HEADLINE_THEOREMS))
        output = ("2 modules, 24 constants, 9 theorem constants\n"
                  "Compiler helpers excluded from replay: 5\n"
                  "Identical shared equational theorem records: 4\n"
                  "Axioms: #[Quot.sound, Classical.choice, propext]\n" +
                  "".join(f"Dependency check: {r} uses #[{', '.join(v)}]\n"
                          for r, v in paths.items()) +
                  "Kernel replay passed for 24 constants\n")
        verify.check_replay(output, 2, paths)
        dependency = paths[roots[0]][0]
        for mutation in (output.replace(roots[-1], roots[0]), output.replace(dependency, "Paper.X"),
                         output.replace(dependency + ", ", "")):
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                verify.check_replay(mutation, 2, paths)


class KernelChecks(unittest.TestCase):
    """Bypass the source scanner to test the independent object-level checks."""

    def replay_fixture(self, source):
        with tempfile.TemporaryDirectory() as folder:
            fixture = Path(folder) / "FinalLayer.lean"
            fixture.write_text(source, encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=folder)
            compiled = subprocess.run(
                ["lean", "-R", folder, "-o", str(fixture.with_suffix(".olean")), str(fixture)],
                env=env, cwd=verify.ROOT, text=True, capture_output=True)
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", "audit/Replay.lean", "FinalLayer"],
                env=env, cwd=verify.ROOT, text=True, capture_output=True)
            return result.returncode, result.stdout + result.stderr

    def siblings(self, first, second):
        with tempfile.TemporaryDirectory() as folder:
            env = dict(os.environ, LEAN_PATH=folder)
            modules = {"FinalLayer.A": first, "FinalLayer.B": second,
                       "FinalLayer": "import FinalLayer.A\nimport FinalLayer.B\n"}
            for name, source in modules.items():
                fixture = Path(folder, *name.split(".")).with_suffix(".lean")
                fixture.parent.mkdir(parents=True, exist_ok=True)
                fixture.write_text(source, encoding="utf-8")
                compiled = subprocess.run(
                    ["lean", "-R", folder, "-o", str(fixture.with_suffix(".olean")), str(fixture)],
                    env=env, cwd=verify.ROOT, text=True, capture_output=True)
                self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", "audit/Replay.lean", *modules],
                env=env, cwd=verify.ROOT, text=True, capture_output=True)
            return result.returncode, result.stdout + result.stderr

    def test_equation_record_identity(self):
        proof = "theorem Shared.eq_1 : True := True.intro\n"
        code, log = self.siblings(proof, proof)
        self.assertEqual(code, 0, log)
        self.assertIn("Identical shared equational theorem records: 1", log)
        code, log = self.siblings(proof, "theorem Shared.eq_1 : True := id True.intro\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Conflicting project constant: Shared.eq_1", log)

    def test_reject_duplicate_non_equations(self):
        proof = "theorem shared : True := True.intro\n"
        for other in (proof, "theorem shared : True := (fun h : True => h) True.intro\n"):
            with self.subTest(other=other):
                code, log = self.siblings(proof, other)
                self.assertNotEqual(code, 0, log)
                self.assertIn("Conflicting project constant: shared", log)

    def test_focused_output_is_not_a_kernel_replay(self):
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            verify.check_replay("Focused checks passed on existing objects. No rebuild or kernel replay.", 1)

    def test_isolated_replay(self):
        code, log = self.replay_fixture("private theorem witness : True := True.intro\n")
        self.assertEqual(code, 0, log)
        self.assertIn("Kernel replay passed", log)

    def test_private_unused_axiom_rejected(self):
        code, log = self.replay_fixture("private axiom hidden : False\ntheorem ok : True := True.intro\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Project axiom", log)

    def test_unsafe_axiom_is_not_a_compiler_helper(self):
        code, log = self.replay_fixture("private unsafe axiom hidden : Nat\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Project axiom", log)

    def test_generated_name_alone_does_not_exempt_an_axiom(self):
        code, log = self.replay_fixture("unsafe axiom Fake._spec_1 : Nat\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Project axiom", log)

    def test_compiler_specialization_replayed(self):
        code, log = self.replay_fixture("def bump (xs : List Nat) := xs.map (fun x => x+1)\n")
        self.assertEqual(code, 0, log)
        self.assertIn("Kernel replay passed", log)

    def test_private_unused_placeholder_rejected(self):
        code, log = self.replay_fixture("private theorem unfinished : False := by sorry\n")
        self.assertNotEqual(code, 0, log)
        self.assertIn("Unexpected axiom: sorryAx", log)


if __name__ == "__main__":
    unittest.main()
