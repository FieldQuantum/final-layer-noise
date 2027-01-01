import Paper.BlochRate
import Paper.SphereAxis
import Paper.BasisTraceDefs

/-!
# Effective rate for every physical measurement basis (SM S7)

The output rotation acts on the Kraus channel after its noise. The Bloch axis
therefore pulls back by the transpose of the original linear action. We use
compactness and the established projection law of `dirU2` to show that all
unit Bloch directions have an actual basis.
-/

set_option autoImplicit false
namespace Paper.BlochRate
open Finset Matrix FinalLayer MeasureTheory Paper.Circuit Paper.ChannelsConcrete
open Paper.HaarMeasure Paper.BasisTrace Paper.SphereAxis
noncomputable section

/-- The map from physical bases to Bloch axes is onto the whole unit sphere.
A missing direction would leave an open cap with positive measure empty. -/
theorem exists_basis {v : Fin 3 → ℝ} (hv : normSq3 v = 1) :
    ∃ V : Gate Qubit, dirU2 V = v := by
  have hr : radius v = 1 := by
    change Real.sqrt (normSq3 v) = 1
    rw [hv, Real.sqrt_one]
  have hcont : Continuous fun W : Gate Qubit => dot3 v (dirU2 W) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul
      ((continuous_apply i).comp continuous_dirU2)
  obtain ⟨V, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hle : 1 ≤ dot3 v (dirU2 V) := by
    by_contra! hlt
    have hP := uniformProjection_dirU2 v (by rw [hr]; norm_num) _ _ hlt.le
    have hempty : {W : Gate Qubit | dot3 v (dirU2 V) < dot3 v (dirU2 W) ∧
        dot3 v (dirU2 W) < 1} = ∅ := by
      ext W
      exact iff_of_false (fun h => not_lt_of_ge (hmax (Set.mem_univ W)) h.1) id
    rw [hempty, measureReal_empty, hr, min_self] at hP
    have hm := max_lt hlt (show (-1 : ℝ) < 1 by norm_num)
    have hp : 0 < 1 - max (dot3 v (dirU2 V)) (-1) := by linarith
    rw [max_eq_right hp.le] at hP
    linarith
  have hn : normSq3 (dirU2 V - v) = 0 := by
    apply le_antisymm _ (normSq3_nonneg _)
    have he : normSq3 (dirU2 V - v) = normSq3 (dirU2 V) + normSq3 v -
        2 * dot3 v (dirU2 V) := by
      simp only [normSq3, dot3, Pi.sub_apply, Fin.sum_univ_three]
      ring
    rw [he, hv, show normSq3 (dirU2 V) = 1 from dirU2_normSq V]
    linarith
  exact ⟨V, sub_eq_zero.mp (normSq3_eq_zero.mp hn)⟩

theorem basis_projector (V : Gate Qubit) :
    star V.val * proj0 * V.val = blochDensity (dirU2 V) := by
  simpa [blochDensity] using conj_proj_eq_dirU2 V false

private theorem trace_Z_rotate (N : QubitChannel) (V : Gate Qubit) (M : Mat Qubit) :
    (sigma 2 * applyChannel (rotateChannel N V) M).trace.re =
      ∑ i : Fin 3, dirU2 V i * (sigma i * applyChannel N M).trace.re := by
  rw [apply_rotateChannel, ← mul_assoc, Matrix.trace_mul_cycle,
    ← mul_assoc, conj_Z_eq_dirU2, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul]
  simp [smul_eq_mul]

theorem shift_rotate (N : QubitChannel) (V : Gate Qubit) :
    blochShift (rotateChannel N V) 2 = dot3 (dirU2 V) (blochShift N) :=
  trace_Z_rotate N V _

theorem readout_rotate (N : QubitChannel) (V : Gate Qubit) :
    readoutBloch (rotateChannel N V) = pull N (dirU2 V) := by
  funext j
  simp only [readoutBloch, blochLinear, trace_Z_rotate, pull, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Physical effective rate and local effect, in the original coordinates. -/
theorem basis_formula (N : QubitChannel) (V : Gate Qubit) :
    let v := dirU2 V
    adjointChannel N (star V.val * proj0 * V.val) =
      ((1 / 2 : ℝ) : ℂ) • ((((1 + dot3 v (blochShift N) : ℝ) : ℂ) • (1 : Mat Qubit)) +
        ∑ k : Fin 3, ((pull N v k : ℝ) : ℂ) • sigma k) ∧
    gammaEff (rotateChannel N V) = axisRate N v ∧
    gammaEff (rotateChannel N V) * fillBias (rotateChannel N V) =
      (gammaEff (rotateChannel N V) + dot3 v (blochShift N)) / 2 := by
  have h := effect0_bloch_formula (rotateChannel N V)
  dsimp only at h
  rw [effect0_rotateChannel, shift_rotate, readout_rotate] at h
  exact h

theorem gammaEff_rotate (N : QubitChannel) (V : Gate Qubit) :
    gammaEff (rotateChannel N V) = 1 - Real.sqrt (normSq3 (pull N (dirU2 V))) :=
  (basis_formula N V).2.1

theorem nonunital_all_bases (N : QubitChannel) (hn : applyChannel N 1 ≠ 1) :
    0 < 1 - Real.sqrt (1 - normSq3 (blochShift N)) ∧
    1 - Real.sqrt (1 - normSq3 (blochShift N)) ≤
      ⨅ V : Gate Qubit, gammaEff (rotateChannel N V) := by
  refine ⟨(nonunital_axisRate N hn).1, le_ciInf fun V => ?_⟩
  rw [(basis_formula N V).2.1]
  exact axisRate_lower N (dirU2_normSq V)

theorem axis_effect (N : QubitChannel) {v : Fin 3 → ℝ} (hv : normSq3 v = 1) :
    adjointChannel N (blochDensity v) =
      ((1 / 2 : ℝ) : ℂ) • ((((1 + dot3 v (blochShift N) : ℝ) : ℂ) • (1 : Mat Qubit)) +
        ∑ k : Fin 3, ((pull N v k : ℝ) : ℂ) • sigma k) := by
  obtain ⟨V, rfl⟩ := exists_basis hv
  rw [← basis_projector]
  exact (basis_formula N V).1

/-- The exact gap of the sorted eigenvalues coincides with the probability
range of the original channel measured in the chosen output basis. -/
theorem physical_probability_width (N : QubitChannel) (V : Gate Qubit) :
    ∃ u : Fin 3 → ℝ, normSq3 u = 1 ∧ normSq3 (-u) = 1 ∧
      positiveOutcome N (dirU2 V) u - positiveOutcome N (dirU2 V) (-u) =
        lamHi (rotateChannel N V) - lamLo (rotateChannel N V) ∧
      ∀ x, normSq3 x ≤ 1 →
        positiveOutcome N (dirU2 V) (-u) ≤ positiveOutcome N (dirU2 V) x ∧
        positiveOutcome N (dirU2 V) x ≤ positiveOutcome N (dirU2 V) u := by
  have he : lamHi (rotateChannel N V) - lamLo (rotateChannel N V) =
      radius (pull N (dirU2 V)) := by
    have h := (basis_formula N V).2.1
    unfold gammaEff rate axisRate at h
    linarith
  rw [he]
  exact probability_width N (dirU2 V)

end
end Paper.BlochRate
