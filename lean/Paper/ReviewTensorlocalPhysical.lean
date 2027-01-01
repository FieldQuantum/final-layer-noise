import Paper.ReviewTensorlocalIteration
import Paper.MaskAverageLaw

/-!
# Methods, physical sliding and the individual Bernoulli mark

Use the same signed bit normalization and the same constants for both
history comparisons. The auxiliary selection is averaged over the old
region at an arbitrary fixed exterior mask.
-/
set_option autoImplicit false
namespace Paper.Methods

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.BlockIteration
open Paper.WholeCost Paper.Sampler
noncomputable section

variable {L d w : ℕ}

/-- The joint mass of choosing a specified site and flagging that site.
The mask law is restricted to the old region, after the exterior is fixed. -/
theorem flag_mass {V : Type} [DecidableEq V] (γ : ℝ) {Y U : Finset V}
    (hU : U ⊆ Y) (x : ↥U) :
    (∑ r : ↥U, ∑ S ∈ Y.powerset,
      if r = x ∧ r.val ∈ S then maskWeightOn Y γ S else 0) / U.card =
      γ / (U.card : ℝ) := by
  have h := maskWeightOn_pushforward_pattern γ (fun _ : Fin 1 × Fin 1 => x.val)
    (fun _ => hU x.property) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => true)
  have he : (∑ S ∈ Y.powerset, if x.val ∈ S then maskWeightOn Y γ S else 0) = γ := by
    rw [← sum_filter]
    simpa [patternWeight] using h
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp only [true_and,he]
  · intro r _ hr
    simp [hr]

/-- Physical SU gate law with an arbitrary fixed basis and any retained set. -/
theorem sliding_bit (hd : 4 ≤ d) (hp : UnreadPair d)
    (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L)
    (R : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L) :
    let B := retainedWindow T w i
    let C := extendedWindow T d w i \ B
    lossNorm CycleCircuit.standard d R B C i ∅ ≤
      (distanceCoefficient d + 16 * exp 1) / 2 * (sites L * exp (-WholeCost.rate d*w)) := by
  intro B C
  have hd1 : 1 ≤ d := by omega
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hc).2 hb
  rw [(lossNorm_eq CycleCircuit.standard_cyclic hL hd R hBC i ∅).2,
    CycleCircuit.standard_meanResidual,sdiff_empty]
  exact (div_le_div_of_nonneg_right (direct_sliding_at hd1 hp hw hbig T i)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The exact leaf form with the common discount of the physical
window and complete unobserved blocks. -/
theorem physical_leaf (hd : 4 ≤ d) (hp : PairEstimate d) (H : Parameters)
    (hB : H.B = bound d) (hr : H.lam = WholeCost.rate d) (hv : H.v = discount)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-H.lam/2*w) ≤ 1)
    (R : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L) (P Q : Labels)
    (hcap : P.card + Q.card ≤ w) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    Holes d (insert i (B ∪ (Y \ E))) P Prod.fst →
    Holes d (insert i (B ∪ (Y \ E))) Q Prod.snd →
    lossNorm CycleCircuit.standard d R B Y i E ≤ 2 * (H.B/2) * H.ξ^(P.card+Q.card) := by
  intro B Y hP hQ
  have hd1 : 1 ≤ d := by omega
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hN := grid_nonempty hd1 hbig
  have hBY : Disjoint B Y := blockWindow_disjoint_old hd1 hN T w i
  rw [(lossNorm_eq CycleCircuit.standard_cyclic hL hd R hBY i E).2,
    CycleCircuit.standard_meanResidual]
  have h := whole_at hd1 hp hw hbig (not_mem_blockWindow hd1 hN T w i)
    (blockWindow_strip hd1 hN T w i) sdiff_subset hP hQ
  rw [← hB,← hr,← hv] at h
  have hx := (exp_pos _).trans_le H.window
  have h₁ := (BandAudit.window_budget w hwin H.window).trans
    (pow_le_pow_of_le_one hx.le (H.gap.trans H.strict).le hcap)
  have h₂ := pow_le_pow_left₀ H.discount H.discount_le (P.card+Q.card)
  refine (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ h₂) H.leaf_nn)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end
end Paper.Methods
