#!/usr/bin/env python3
"""
Clean-room strict verification harness for the `Paper` Lean 4 formalization.

Checks performed:
  1. Static hygiene scan (comment/string-stripped) forbidding `sorry`, `admit`,
     `axiom`, `unsafe`, `opaque`, `constant`, `maxHeartbeats`, `sorryAx`,
     `implemented_by`, `extern`, `native_decide`, and `partial` in every
     `Paper/*.lean` file and `Paper.lean`.
  2. Integrity check ensuring `FinalLayer/` has zero local edits (when in git).
  3. Strict compiler check (`lake env lean -DwarningAsError=true`) on every
     `Paper/*.lean` file and `Paper.lean`, plus `lake build Paper`.
  4. Kernel `#print axioms` audit across headline theorems from all 15 modules,
     asserting that ONLY standard Lean axioms `{propext, Classical.choice, Quot.sound}`
     appear (zero `sorryAx`, zero custom axioms).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent
PAPER_DIR = LEAN_DIR / "Paper"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_WORDS = [
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "opaque",
    "constant",
    "maxHeartbeats",
    "sorryAx",
    "implemented_by",
    "extern",
    "native_decide",
    "partial",
]

MODULES = [
    "VacuityAudit",
    "HaarMeasure",
    "Circuit",
    "LightCone",
    "Sampler",
    "ChannelsConcrete",
    "SphereAxis",
    "SingleSiteConcrete",
    "FixedInterfaces",
    "CoarseGrid",
    "LocalGeometry",
    "SwapScheduleConcrete",
    "CircuitDisintegration",
    "LocalEstimateConcrete",
    "MainTheorems",
]

HEADLINE_THEOREMS = [
    # 1. Vacuity audit of original FinalLayer/
    "Paper.VacuityAudit.layerInput_zero_false",
    "Paper.VacuityAudit.layerEndpoint_zero_false",
    "Paper.VacuityAudit.layerBoxes_false",
    "Paper.VacuityAudit.round_with_interior_false",
    "Paper.VacuityAudit.markedSweep_false",
    "Paper.VacuityAudit.rectanglePaths_forced_zero",
    # 2. Haar measure & concrete 2D circuit
    "Paper.HaarMeasure.concrete_haar_qubit",
    "Paper.HaarMeasure.concrete_haar_pauli_update",
    "Paper.HaarMeasure.concrete_haar_swap_update",
    "Paper.Circuit.walsh_bornProb_eq_expectZ",
    "Paper.Circuit.circuitState_absorb_singles",
    # 3. Light-cone factorization & concrete row sampler
    "Paper.LightCone.circuit_light_cone_factorization",
    "Paper.LightCone.circuit_localMoments",
    "Paper.Sampler.rowSampler_tv_bound",
    "Paper.Sampler.revelation_history",
    "Paper.Sampler.deltaSite_le_sum_cov",
    # 4. Concrete CPTP channels, Table I, Bloch, Weyl & entangled perturbation
    "Paper.ChannelsConcrete.concrete_effects_decomposition",
    "Paper.ChannelsConcrete.nonunital_gammaEff_pos",
    "Paper.ChannelsConcrete.noisyBorn_eq_mask_mixture",
    "Paper.ChannelsConcrete.noisyCircuit_tv_reduction",
    "Paper.ChannelsConcrete.bloch_contraction_and_S55",
    "Paper.ChannelsConcrete.table1_depolarizing",
    "Paper.ChannelsConcrete.table1_amplitudeDamping",
    "Paper.ChannelsConcrete.table1_genAmplitudeDamping",
    "Paper.ChannelsConcrete.table1_pauli",
    "Paper.ChannelsConcrete.table1_z_dephasing",
    "Paper.ChannelsConcrete.table1_unitary",
    "Paper.ChannelsConcrete.tilted_damping_bounds",
    "Paper.ChannelsConcrete.weyl_gammaEff_perturbation",
    "Paper.ChannelsConcrete.noisyBorn_tv_perturbation",
    # 5. Spherical AxisLaw & concrete single-site deletion / lower-half coupling
    "Paper.SphereAxis.concreteAxisLaw",
    "Paper.SingleSiteConcrete.concrete_block_singleData",
    "Paper.SingleSiteConcrete.symBlockErr_singleData",
    "Paper.SingleSiteConcrete.lower_half_mask_coupling",
    # 6. Repaired Section II interfaces & inhabitability certificates
    "Paper.FixedInterfaces.strict_sampling_of_regions",
    "Paper.FixedInterfaces.strictRound_inhabited",
    "Paper.FixedInterfaces.strictMarkedSweep_inhabited",
    "Paper.FixedInterfaces.strictLayerBoxes_zero_grid_inhabited",
    # 7. Coarse grid, explicit d0 feasibility, causal geometry, swap schedules
    "Paper.CoarseGrid.exists_d0_feasibility",
    "Paper.LocalGeometry.terminalG_causal_separation",
    "Paper.LocalGeometry.concrete_forward_round",
    "Paper.LocalGeometry.black_witness_boxes",
    "Paper.LocalGeometry.white_witness_boxes",
    "Paper.SwapScheduleConcrete.concrete_box_schedule",
    # 8. Circuit disintegration, output twirl, & concrete Proposition 1
    "Paper.CircuitDisintegration.terminal_disintegration",
    "Paper.CircuitDisintegration.output_twirl_selected",
    "Paper.LocalEstimateConcrete.concrete_two_point_estimate",
    # 9. End-to-end concrete Theorems 1 & 2, SM Secs. VI.B & VI.C
    "Paper.MainTheorems.pairMean_eq_integral_condCovOn",
    "Paper.MainTheorems.step_error_strictRegionalSite",
    "Paper.MainTheorems.concrete_theorem1_retained",
    "Paper.MainTheorems.concrete_theorem2_channel",
    "Paper.MainTheorems.concrete_second_moment_bound",
    "Paper.MainTheorems.finite_precision_clipping_tv",
    "Paper.MainTheorems.finite_precision_total_budget",
    "Paper.MainTheorems.backward_cone_strip_height",
]


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_hygiene(files: list[Path]) -> tuple[bool, int, int]:
    print("=== [1/4] Static Hygiene Scan (zero sorry/admit/axiom/unsafe/maxHeartbeats) ===")
    ok = True
    total_lines = 0
    total_decls = 0
    word_re = re.compile(r"\b(" + "|".join(re.escape(w) for w in FORBIDDEN_WORDS) + r")\b")
    decl_re = re.compile(r"^(?:private\s+)?(?:theorem|lemma|def|structure|inductive|abbrev)\s+", re.M)

    for path in files:
        raw = path.read_text(encoding="utf-8")
        total_lines += len(raw.splitlines())
        clean = strip_lean_comments_and_strings(raw)
        total_decls += len(decl_re.findall(clean))
        for lineno, line in enumerate(clean.splitlines(), start=1):
            m = word_re.search(line)
            if m:
                print(f"  [FAIL] {path.relative_to(LEAN_DIR)}:{lineno}: forbidden token '{m.group(1)}'")
                ok = False
    if ok:
        print(f"  [PASS] {len(files)} files, {total_lines} lines, {total_decls} declarations: ZERO forbidden tokens.")
    return ok, total_lines, total_decls


def check_finallayer_untouched() -> bool:
    print("=== [2/4] Original FinalLayer/ Integrity Check ===")
    repo_root = LEAN_DIR.parent
    if not (repo_root / ".git").exists():
        print("  [SKIP] Not a git repository.")
        return True
    res = subprocess.run(
        ["git", "status", "--porcelain", "--", "lean/FinalLayer"],
        cwd=repo_root,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print(f"  [FAIL] git status failed: {res.stderr.strip()}")
        return False
    if res.stdout.strip():
        print(f"  [FAIL] lean/FinalLayer has modifications:\n{res.stdout}")
        return False
    print("  [PASS] lean/FinalLayer/ has ZERO modifications.")
    return True


def check_compilation(files: list[Path]) -> bool:
    print("=== [3/4] Strict Compilation (`lake build Paper` + `lake env lean -DwarningAsError=true`) ===")
    res = subprocess.run(["lake", "build", "Paper"], cwd=LEAN_DIR, capture_output=True, text=True)
    if res.returncode != 0:
        print(f"  [FAIL] lake build Paper failed (exit {res.returncode}):\n{res.stdout}\n{res.stderr}")
        return False
    print("  [PASS] lake build Paper succeeded.")

    for path in files:
        rel = str(path.relative_to(LEAN_DIR))
        r = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", rel],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
        )
        if r.returncode != 0 or r.stdout.strip() or r.stderr.strip():
            print(f"  [FAIL] {rel} failed strict -DwarningAsError=true check:")
            if r.stdout.strip():
                print(r.stdout)
            if r.stderr.strip():
                print(r.stderr)
            return False
        print(f"  [PASS] {rel} (0 errors, 0 warnings)")
    return True


def check_axioms() -> bool:
    print(f"=== [4/4] Kernel `#print axioms` Audit ({len(HEADLINE_THEOREMS)} headline theorems) ===")
    script_lines = ["import Paper"] + [f"#print axioms {thm}" for thm in HEADLINE_THEOREMS]
    script = "\n".join(script_lines) + "\n"
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=script,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        print(f"  [FAIL] Axiom audit command failed (exit {r.returncode}):\n{r.stdout}\n{r.stderr}")
        return False

    found: dict[str, set[str]] = {}
    dep_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    none_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    for line in r.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        m1 = dep_re.match(line)
        m2 = none_re.match(line)
        if m1:
            thm = m1.group(1)
            axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            found[thm] = axs
        elif m2:
            found[m2.group(1)] = set()
        else:
            print(f"  [WARN] Unexpected axiom output line: {line}")

    ok = True
    all_used: set[str] = set()
    for thm in HEADLINE_THEOREMS:
        if thm not in found:
            print(f"  [FAIL] Missing axiom report for {thm}")
            ok = False
            continue
        axs = found[thm]
        all_used |= axs
        disallowed = axs - ALLOWED_AXIOMS
        if disallowed:
            print(f"  [FAIL] {thm} depends on disallowed axioms: {sorted(disallowed)}")
            ok = False
        else:
            print(f"  [OK] {thm}: {sorted(axs)}")
    if ok:
        print(
            f"  [PASS] All {len(HEADLINE_THEOREMS)}/{len(HEADLINE_THEOREMS)} headline theorems "
            f"verified. Axioms used: {sorted(all_used)} ⊆ {sorted(ALLOWED_AXIOMS)}."
        )
    return ok


def main() -> int:
    ver = subprocess.run(["lake", "env", "lean", "--version"], cwd=LEAN_DIR, capture_output=True, text=True)
    if ver.returncode == 0 and ver.stdout.strip():
        print(ver.stdout.strip())
    files = [PAPER_DIR / f"{m}.lean" for m in MODULES] + [LEAN_DIR / "Paper.lean"]
    for p in files:
        if not p.exists():
            print(f"[ERROR] Missing expected file: {p}")
            return 1

    ok1, _, _ = check_hygiene(files)
    ok2 = check_finallayer_untouched()
    ok3 = check_compilation(files)
    ok4 = check_axioms()

    print()
    if ok1 and ok2 and ok3 and ok4:
        print("ALL STRICT VERIFICATION CHECKS PASSED (100%).")
        return 0
    print("VERIFICATION FAILED.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
