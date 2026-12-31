"""Small offline CI tests. No Git checkout, network or project compilation required."""
from contextlib import redirect_stdout
from graphlib import CycleError
from io import StringIO
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import os
import subprocess
import tempfile
import unittest

import ci_plan as ci
import verify


class SourceLintTests(unittest.TestCase):
    def test_named_declarations_only(self):
        code = verify.strip_lean_comments_and_strings('''
namespace Paper.Foo
noncomputable section
-- theorem comment
/- theorem hidden -/
@[simp] theorem one : True := by trivial
private theorem localProof : True := by trivial
namespace Inner
lemma two : True := by trivial
end Inner
end
def item := "theorem fake"
end Paper.Foo
''')
        codes = {"Paper.Foo": code}
        ok = ["Paper.Foo.one", "Paper.Foo.Inner.two"]
        rows = [SimpleNamespace(names=ok)]
        self.assertEqual(ci.check_names(codes, rows, ok + ["Paper.Foo.item"]), 2)
        for suffix in ("two", "item", "comment", "hidden", "fake", "localProof"):
            with self.subTest(suffix=suffix), self.assertRaisesRegex(ValueError, "Invalid source"):
                ci.check_names(codes, [SimpleNamespace(names=["Paper.Foo." + suffix])], [])
        with self.assertRaisesRegex(ValueError, "missing entry"):
            ci.check_names(codes, rows, ["Paper.Nonexistent"])
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            ci.check_names({**codes, "Paper.Repeated": code}, rows, [])
        with self.assertRaisesRegex(ValueError, "Invalid source"):
            ci.check_names({"Paper.VacuityAudit": code}, rows, [])


class PlanTests(unittest.TestCase):
    deps = {"Paper.Main": {"Paper.A", "Paper.B"}, "Paper.A": {"Paper.X"},
            "Paper.B": {"Paper.X"}, "Paper.X": set(), "Paper.Unrelated": set()}

    def test_import_closed_and_downstream(self):
        result = ci.plan(self.deps, {"lean/Paper/A.lean"})
        self.assertEqual(result.affected, {"Paper.A", "Paper.Main"})
        self.assertEqual(set(result.graph), set(self.deps) - {"Paper.Unrelated"})
        self.assertTrue(result.kernel_tests)
        self.assertFalse(result.broad)
        small = ci.plan(self.deps, {"lean/Paper/A.lean"}, limit=3)
        self.assertEqual(set(small.graph), {"Paper.X", "Paper.A"})
        self.assertIn("Deferred: Paper.Main", small.summary())
        self.assertFalse(ci.plan(self.deps, {"lean/Paper/Main.lean"}, limit=2).graph)

    def test_conservative_scope_and_priority(self):
        for base in (None, {"lean/lean-toolchain"}, {"lean/lake-manifest.json"}):
            with self.subTest(base=base):
                result = ci.plan(self.deps, base, recent={"lean/Paper/B.lean"}, limit=2)
                self.assertTrue(result.broad)
                self.assertEqual(result.affected, set(self.deps))
                self.assertEqual(set(result.graph), {"Paper.X", "Paper.B"})

    def test_prefer_shared_recent_closure_on_broad_build(self):
        graph = {"Paper.A": {"Paper.W", "Paper.X"}, "Paper.B": {"Paper.Y", "Paper.Z"},
                 "Paper.C": {"Paper.B"}, "Paper.W": set(), "Paper.X": set(),
                 "Paper.Y": set(), "Paper.Z": set()}
        edits = {"lean/Paper/A.lean", "lean/Paper/B.lean", "lean/Paper/C.lean"}
        for changed in (None, {"lean/ci_plan.py"}, {"lean/test_ci_plan.py"}):
            with self.subTest(changed=changed):
                p = ci.plan(graph, changed, recent=edits, limit=4)
                self.assertTrue(p.broad and p.kernel_tests)
                self.assertEqual(p.affected, set(graph))
                self.assertEqual(set(p.graph), {"Paper.B", "Paper.C", "Paper.Y", "Paper.Z"})
        # A regular modification of the independent module still checks its own dependencies.
        p = ci.plan(graph, {"lean/Paper/A.lean"}, recent=edits, limit=4)
        self.assertEqual(set(p.graph), {"Paper.A", "Paper.W", "Paper.X"})

    @patch("ci_plan.git_paths")
    @patch("ci_plan.subprocess.run")
    def test_last_proof_edit_uses_first_parent(self, run, paths):
        run.return_value = subprocess.CompletedProcess([], 0, "a" * 40 + " " + "b" * 40)
        paths.return_value = {"lean/Paper/Leaf.lean"}
        self.assertEqual(ci.previous_paths(), paths.return_value)
        paths.assert_called_once_with("a" * 40)
        self.assertIn("--first-parent", run.call_args.args[0])
        self.assertIn(":(top,glob)**/*.lean", run.call_args.args[0])
        run.return_value = subprocess.CompletedProcess([], 0, "")
        self.assertFalse(ci.previous_paths())
        paths.assert_called_once()

    def test_document_and_band_paths(self):
        docs = ci.plan(self.deps, {"lean/README.md"})
        self.assertFalse(docs.graph)
        self.assertFalse(docs.kernel_tests)
        depth_graph = {ci.DEPTH: set(), "Paper.User": {ci.DEPTH}}
        self.assertEqual(ci.plan(depth_graph, {"paper/SM.tex"}).graph, {ci.DEPTH: set()})
        self.assertEqual(ci.plan(depth_graph, {"lean/Paper/DepthNumbers.lean"}).graph, depth_graph)
        band = "proof-optimizations/2026-12-24_214417/BandNoiseAudit.lean"
        self.assertEqual(ci.plan({verify.BAND: set()}, {band}).graph, {verify.BAND: set()})
        self.assertTrue(ci.plan({}, {"lean/audit/Contracts.lean"}).kernel_tests)
        with self.assertRaises(ValueError):
            ci.plan({"../untrusted": set()}, None)
        with self.assertRaises(CycleError):
            ci.plan({"Paper.Bad": {"Paper.Bad"}}, set())

    @patch("ci_plan.subprocess.run")
    def test_diff_accepts_only_shas_and_preserves_filenames(self, run):
        self.assertIsNone(ci.git_paths("0" * 40))
        self.assertIsNone(ci.git_paths(""))
        with self.assertRaises(ValueError):
            ci.git_paths("--stat")
        run.assert_not_called()
        run.return_value = subprocess.CompletedProcess([], 0, b"lean/Foo.lean\0other\nname\0")
        self.assertEqual(ci.git_paths("a" * 40), {"lean/Foo.lean", "other\nname"})
        args = run.call_args.args[0]
        self.assertIn("--no-renames", args)
        self.assertIn("-z", args)
        self.assertEqual(args[-1], "--")
        run.return_value.returncode = 128
        self.assertIsNone(ci.git_paths("b" * 40))

    def test_isolated_build_and_targeted_cache(self):
        graph = {"Paper.X": set()}
        codes = {"Paper.X": "import Mathlib.Data.Real.Basic\n", "Paper.Y": "import Mathlib.Topology.Basic\n"}
        with patch.dict(os.environ, {"LEAN_PATH": "/stale-project-cache"}), \
             patch.object(verify, "dependencies", return_value=["/pinned"]) as deps, \
             patch.object(verify, "rebuild") as build, \
             patch.object(subprocess, "run") as run:
            ci.compile_plan(graph, codes)
            run.assert_called_once_with(["lake", "exe", "cache", "get", "Mathlib.Data.Real.Basic"],
                                        cwd=verify.ROOT, check=True)
            deps.assert_called_once_with()
            modules, folder, env, jobs = build.call_args.args
            self.assertEqual(modules, graph)
            self.assertFalse(folder.exists())
            self.assertEqual(env["LEAN_PATH"].split(os.pathsep), [str(folder), "/pinned"])
            self.assertIsNone(build.call_args.kwargs["report_root"])
            self.assertEqual(jobs, 2)

    def test_partial_rebuild_does_not_need_the_library_root(self):
        def mock_compiler(cmd, *, env):
            self.assertIn("-DwarningAsError=true", cmd)
            Path(cmd[cmd.index("-o") + 1]).touch()
            return ""

        graph = {"Paper.Leaf": set(), "Paper.Top": {"Paper.Leaf"}}
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()), \
             patch.object(verify, "run", side_effect=mock_compiler) as compiler:
            self.assertEqual(verify.rebuild(graph, Path(tmp), {}, 2, report_root=None), "")
            self.assertEqual([c.args[0][-1] for c in compiler.call_args_list],
                             ["Paper/Leaf.lean", "Paper/Top.lean"])

    def test_large_certificate_keeps_every_module_and_import(self):
        cert = ci.COUNT_CERTIFICATE
        graph = {"Paper.Top": {"Paper.Later", "Paper.Other"}, "Paper.Kernel": set(),
                 cert: {"Paper.Kernel"}, "Paper.Later": {cert, "Paper.Kernel"},
                 "Paper.Other": set()}
        original = {k: v.copy() for k, v in graph.items()}
        env = {"LEAN_PATH": "fresh"}
        seen = set()

        def compiler(cmd, *, env):
            self.assertEqual(env["LEAN_PATH"], "fresh")
            source = Path(cmd[-1])
            name = ".".join(source.with_suffix("").parts)
            self.assertNotIn(name, seen)
            self.assertTrue(graph[name] <= seen)
            self.assertIn("-DwarningAsError=true", cmd)
            self.assertEqual("-DElab.async=false" in cmd, name == cert)
            if name == cert:
                self.assertEqual(seen, {"Paper.Kernel", "Paper.Other"})
                self.assertIn("-j1", cmd)
            Path(cmd[cmd.index("-o") + 1]).touch()
            seen.add(name)
            return ""

        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()) as log, \
             patch.object(verify, "run", side_effect=compiler), \
             patch.object(ci, "wait", side_effect=[SimpleNamespace(done=set()),
                                                  SimpleNamespace(done={True})]):
            ci.rebuild_selected(graph, Path(tmp), env)
            self.assertEqual(seen, set(graph))
            self.assertEqual(graph, original)
            self.assertIn("Still checking " + cert, log.getvalue())

    def test_large_certificate_failure_propagates(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()), \
             patch.object(verify, "run", side_effect=ValueError("reduction failed")) as run:
            with self.assertRaisesRegex(ValueError, "reduction failed"):
                ci.rebuild_selected({ci.COUNT_CERTIFICATE: set(), "Paper.User": {ci.COUNT_CERTIFICATE}},
                                    Path(tmp), {})
            run.assert_called_once()

    def test_certificate_requires_object_and_clean_diagnostics(self):
        def warning(cmd, *, env):
            Path(cmd[cmd.index("-o") + 1]).touch()
            return "unexpected diagnostic"

        for compiler in (warning, lambda cmd, **kwargs: ""):
            with self.subTest(compiler=compiler), tempfile.TemporaryDirectory() as tmp, \
                 redirect_stdout(StringIO()), patch.object(verify, "run", side_effect=compiler):
                with self.assertRaisesRegex(ValueError, "missing object or unexpected output"):
                    ci.rebuild_selected({ci.COUNT_CERTIFICATE: set()}, Path(tmp), {})

    def test_lint_only_does_not_read_history_or_compile(self):
        with patch("sys.argv", ["ci_plan.py", "--lint-only"]), \
             patch.object(verify, "inventory", return_value=({}, self.deps, {})), \
             patch.object(ci, "lint") as lint, patch.object(subprocess, "run") as command:
            ci.main()
            lint.assert_called_once_with({}, {})
            command.assert_not_called()

    def test_github_outputs_are_fixed_booleans(self):
        with tempfile.TemporaryDirectory() as tmp:
            output, summary = Path(tmp) / "output", Path(tmp) / "summary"
            env = {"GITHUB_OUTPUT": str(output), "GITHUB_STEP_SUMMARY": str(summary)}
            with patch.dict(os.environ, env), patch("sys.argv", ["ci_plan.py", "--github"]), \
                 patch.object(verify, "inventory", return_value=({}, self.deps, {})), \
                 patch.object(ci, "previous_paths", return_value=set()), \
                 patch.object(ci, "git_paths", return_value={"lean/README.md", "x\nbuild=true"}), \
                 patch.object(ci, "lint"), patch.object(ci, "compile_plan") as build, \
                 redirect_stdout(StringIO()):
                ci.main()
                build.assert_not_called()
            self.assertEqual(output.read_text(), "build=false\nkernel=false\n")
            self.assertIn("manual dispatch", summary.read_text())
            self.assertNotIn("build=true", summary.read_text())


if __name__ == "__main__":
    unittest.main()
