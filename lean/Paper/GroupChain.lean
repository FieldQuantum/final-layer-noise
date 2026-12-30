import Paper.BandChain
import Paper.GroupChainSweep
import Paper.GroupChainDefs
import Paper.GroupCostDefs

/-!
# Two-order error decomposition for grouped partitions and arbitrary schedules

The grouped S6c bound is integrated over the schedule-indexed circuits, then
averaged over independent masks. The result uses the exact spin shifts
employed by the sliding-window and block-deletion arguments.
-/

set_option autoImplicit false
namespace Paper.GroupChain
open Finset FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.HaarMeasure
open Paper.CycleCircuit Paper.GroupOrder
open Paper.BandChain (mask_target_sum)
noncomputable section

variable {L N D : ℕ} {γ : ℝ}

/-- Averaging S6c over Haar gates with the mask still fixed. -/
theorem fixed_mask (σ : ℕ → Fin 4) (P : Partition L N D) (d w : ℕ)
    (S : Finset (Site L)) :
    2 * maskError σ L d w S ≤
      (∑ i ∈ univ \ S, meanResidual σ L d (retainedWindow (univ \ S) w i)
        (extendedWindow (univ \ S) P w i \ retainedWindow (univ \ S) w i) i) +
      ∑ i ∈ univ \ S, meanResidual σ L d (blockWindow (univ \ S) P w i)
        ((univ \ S) ∩ oldRegion P w (blockOf P i).1) i := by
  let T := univ \ S
  let μ := circuitHaar (Index σ L d)
  have hrow (i : Site L) (_ : i ∈ T) :
      Integrable (fun U => rowShift (born σ L d U) T P w i) μ :=
    integrable_residualNorm _ _ _
  have hblock (i : Site L) (_ : i ∈ T) :
      Integrable (fun U => blockShift (born σ L d U) T P w i) μ :=
    integrable_residualNorm _ _ _
  have htv := (integrable_tv_retained (σ := σ) (L := L) (d := d) T w).const_mul (2 : ℝ)
  have h := integral_mono htv
    ((integrable_finset_sum T hrow).add (integrable_finset_sum T hblock))
    (fun U => rowSampler_tv P (born_nonneg σ L d U) (born_sum σ L d U) T w)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_finset_sum T hrow)
    (integrable_finset_sum T hblock), integral_finset_sum T hrow, integral_finset_sum T hblock] at h
  exact h

/-- The factor of two is exact in the conversion from binary TV to spin shift. -/
theorem decomposition_twice (σ : ℕ → Fin 4) (P : Partition L N D) (d w : ℕ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    2 * retainedError σ L d w γ ≤
      (∑ i : Site L, GroupCost.cost σ P d w γ i) + ∑ i : Site L, blockCost σ P d w γ i := by
  have hpos (S : Finset (Site L)) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _)
  have h := sum_le_sum (s := univ) (fun S _ =>
    mul_le_mul_of_nonneg_left (fixed_mask σ P d w S) (hpos S))
  rw [retainedError, Finset.mul_sum]
  simp only [mul_left_comm (maskWeight γ _) (2 : ℝ), mul_add, sum_add_distrib] at h
  rw [mask_target_sum, mask_target_sum] at h
  exact h

/-- Direct input to the scalar closure, using full spin costs on its right side. -/
theorem decomposition (σ : ℕ → Fin 4) (P : Partition L N D) (d w : ℕ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    retainedError σ L d w γ ≤
      (∑ i : Site L, GroupCost.cost σ P d w γ i) + ∑ i : Site L, blockCost σ P d w γ i := by
  have hpos : 0 ≤ retainedError σ L d w γ := by
    apply sum_nonneg
    intro S _
    exact mul_nonneg (mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      (maskError_nonneg σ L d w S)
  exact (le_mul_of_one_le_left hpos (by norm_num : (1 : ℝ) ≤ 2)).trans
    (decomposition_twice σ P d w hγ hγ')

end
end Paper.GroupChain
