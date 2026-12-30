import Paper.WholeCostBit
import Paper.DepthProofThreshold

/-!
# Whole groups for the explicit depth threshold

Apply the signed bit comparison to the partition into triples of shell
blocks on both axes. The threshold is in individual matching layers.
-/
set_option autoImplicit false
namespace Paper.WholeCost
open Finset Real FinalLayer
open Paper.Circuit Paper.GroupOrder Paper.ShellTransfer Paper.BandClosure
open Paper.DepthGeometry (Cyclic)
noncomputable section

/-- Eq. whole-blocks for every cyclic schedule at d ≥ 550. In this
specialization D is the upper bound on the side length of a group. -/
theorem physical_grouped {L d w : ℕ} {σ : ℕ → Fin 4} (hσ : Cyclic σ) (hd : 550 ≤ d)
    (A : Tiling L d) (hfinal : NoSplit A (σ (d-1)))
    (hw : 4*w ≤ L) (hbig : 12*groupSide d ≤ L)
    (R : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L) (P Q : Labels) :
    let G := asPartition hd A
    let B := blockWindow T G w i
    let Y := oldRegion G w (blockOf G i).1
    GroupCost.Holes G (insert i (B ∪ (Y \ E))) P Prod.fst →
    GroupCost.Holes G (insert i (B ∪ (Y \ E))) Q Prod.snd →
    lossNorm σ d R B Y i E ≤ GroupCost.bound (groupSide d) / 2 *
      (sites L * exp (-GroupCost.rate (groupSide d)*w) +
        exp (-(1:ℝ)/3 * ((P.card:ℝ) + Q.card))) := by
  intro G B Y hp hq
  have hN : 3 ≤ blocks L d := Nat.mul_le_mul_left 3 (grid_nonempty G hbig)
  have hL : 2 ≤ L := by have := side_pos G; omega
  have hBY : Disjoint B Y := blockWindow_disjoint_old G T w i
  have hpair := pairEstimate_of_oneCopy σ hd A (DepthProof.one_copy hσ hd hN A hfinal)
  have h := GroupCost.whole_at (C := Y \ E) hpair hw hbig
    (not_mem_blockWindow G T w i) (blockWindow_strip G T w i) sdiff_subset hp hq
  rw [(lossNorm_eq hσ hL (by omega : 4 ≤ d) R hBY i E).2]
  rw [GroupCost.discount_pow,Nat.cast_add] at h
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end Paper.WholeCost
