import Paper.BandChainSweep
import Paper.BandChainDefs
import Paper.SlidingCostDefs
import Paper.AdaptiveWindow

/-!
# Averaging the two-order bound for the actual retained sampler

The deterministic S6c bound is integrated over the physical circuits, then
averaged over independent masks. The result uses the exact spin shifts
employed by the sliding-window and block-deletion arguments.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer MeasureTheory
open Paper.Circuit Paper.CoarseGrid Paper.Sampler Paper.HaarMeasure Paper.MainTheorems
open Paper.SingleSiteConcrete Paper.BandGeometry Paper.BlockOrder Paper.AdaptiveWindow
noncomputable section

variable {L d : ℕ} {γ : ℝ}

/-- Averaging S6c over Haar gates with the mask still fixed. -/
theorem fixed_mask (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ)
    (S : Finset (Site L)) :
    2 * maskError L d w S ≤
      (∑ i ∈ univ \ S, meanResidual L d (retainedWindow (univ \ S) w i)
        (extendedWindow (univ \ S) d w i \ retainedWindow (univ \ S) w i) i) +
      ∑ i ∈ univ \ S, meanResidual L d (blockWindow (univ \ S) d w i)
        ((univ \ S) ∩ oldRegion L d w (blockOf L d i).1) i := by
  let T := univ \ S
  let μ := circuitHaar (Fin (circuitEdges L d).length)
  have hrow (i : Site L) (_ : i ∈ T) :
      Integrable (fun U => rowShift (circuitBorn L d U) T d w i) μ :=
    integrable_residualNorm _ _ _
  have hblock (i : Site L) (_ : i ∈ T) :
      Integrable (fun U => blockShift (circuitBorn L d U) T d w i) μ :=
    integrable_residualNorm _ _ _
  have htv := (integrable_tv_retained (L := L) (d := d) T w).const_mul (2 : ℝ)
  have h := integral_mono htv
    ((integrable_finset_sum T hrow).add (integrable_finset_sum T hblock))
    (fun U => rowSampler_tv hd hN (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) T w)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_finset_sum T hrow)
    (integrable_finset_sum T hblock), integral_finset_sum T hrow, integral_finset_sum T hblock] at h
  exact h

/-- Exchange the mask and target sums, padding lost targets by zeros. -/
theorem mask_target_sum (γ : ℝ) (r : Finset (Site L) → Site L → ℝ) :
    (∑ S : Finset (Site L), maskWeight γ S * ∑ i ∈ univ \ S, r S i) =
    ∑ i : Site L, ∑ S : Finset (Site L), maskWeight γ S *
      (if i ∈ univ \ S then r S i else 0) := by
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← Finset.mul_sum, ← sum_filter]
  have he : univ.filter (fun i => i ∈ univ \ S) = univ \ S := by ext; simp
  rw [he]

/-- The factor of two is exact in the conversion from binary TV to spin shift. -/
theorem decomposition_twice (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    2 * retainedError L d w γ ≤
      (∑ i : Site L, SlidingCost.cost L d w γ i) + ∑ i : Site L, blockCost L d w γ i := by
  have hpos (S : Finset (Site L)) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _)
  have h := sum_le_sum (s := univ) (fun S _ =>
    mul_le_mul_of_nonneg_left (fixed_mask hd hN w S) (hpos S))
  rw [retainedError, Finset.mul_sum]
  simp only [mul_left_comm (maskWeight γ _) (2 : ℝ), mul_add, sum_add_distrib] at h
  rw [mask_target_sum, mask_target_sum] at h
  exact h

/-- Direct input to the scalar closure, using full spin costs on its right side. -/
theorem decomposition (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    retainedError L d w γ ≤
      (∑ i : Site L, SlidingCost.cost L d w γ i) + ∑ i : Site L, blockCost L d w γ i := by
  have hpos : 0 ≤ retainedError L d w γ := by
    apply sum_nonneg
    intro S _
    exact mul_nonneg (mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      (maskError_nonneg L d w S)
  exact (le_mul_of_one_le_left hpos (by norm_num : (1 : ℝ) ≤ 2)).trans
    (decomposition_twice hd hN w hγ hγ')

end
end Paper.BandChain
