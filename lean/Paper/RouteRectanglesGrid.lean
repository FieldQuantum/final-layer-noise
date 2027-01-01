import Paper.RouteRectanglesPair
import Paper.ShellTransferSharp

/-!
# Using the actual S3 tiling in both physical band comparisons

The grid has exactly K consecutive balanced cell intervals per block.
The physical block side is between 20dK and 40dK. The signed estimate
on this same grid supplies the input for either reveal orientation.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.CoarseGrid
open Paper.ReviewWhole (beta)
open Paper.ReviewWhole.Variable (Width q)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

theorem large_grid (H : Width d K) (hL : 12 * (40*d*K) ≤ L) :
    2 ≤ ReviewSlide.count L d K := by
  have hd := Local.depth_large H.deep
  have hk := H.positive
  unfold ReviewSlide.count
  rw [Nat.le_div_iff_mul_le (by positivity)]
  nlinarith

theorem block_width (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (a : ℕ) :
    let M := ReviewSlide.count L d K * K
    let w := axisStart L M ((a+1)*K) - axisStart L M (a*K)
    20*d*K ≤ w ∧ w ≤ 40*d*K := by
  intro M w
  have hd : 1 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  obtain ⟨hl,hu⟩ := ReviewSlide.cell_width_bounds hd H.positive hN
  have hij : a*K ≤ (a+1)*K := Nat.mul_le_mul_right _ (Nat.le_succ a)
  have h₁ := axisStart_gap_ge (L := L) (M := M) hij
  have h₂ := axisStart_gap_le (L := L) (M := M) hij
  have he : (a+1)*K - a*K = K := by rw [Nat.succ_mul,Nat.add_sub_cancel_left]
  rw [he] at h₁ h₂
  exact ⟨(Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_left K hl).trans h₁),
    h₂.trans ((Nat.mul_le_mul_left K hu).trans_eq (Nat.mul_comm _ _))⟩

def partition (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) :
    GroupOrder.Partition L (ReviewSlide.count L d K) (40*d*K) where
  cut _ a := axisStart L (ReviewSlide.count L d K * K) (a*K)
  loc _ x := axisIndex L (ReviewSlide.count L d K * K) x / K
  positive := Nat.mul_pos (Nat.mul_pos (by decide)
    (le_trans (by decide) (Local.depth_large H.deep))) H.positive
  start _ := by simp [axisStart_zero]
  finish _ := axisStart_end (Nat.mul_pos hN H.positive)
  width _ i _ := by
    obtain ⟨hl,hu⟩ := block_width H hN i
    have hd := Local.depth_large H.deep
    have hk := H.positive
    have hp : 0 < 20*d*K := by positivity
    omega
  locate _ x hx := by
    have hd : 1 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
    have hM := Nat.mul_pos hN H.positive
    have hq := (Nat.mul_pos (by decide : 0 < 20) hd).trans_le
      (ReviewSlide.cell_width_bounds hd H.positive hN).1
    have hs := axisIndex_spec hM hq hx
    let y := axisIndex L (ReviewSlide.count L d K * K) x
    have hy : y < (y / K + 1) * K :=
      (Nat.div_lt_iff_lt_mul H.positive).mp (Nat.lt_succ_self _)
    exact ⟨(Nat.div_lt_iff_lt_mul H.positive).mpr (axisIndex_lt hM hq hx),
      (axisStart_mono (Nat.div_mul_le_self y _)).trans hs.1,
      hs.2.trans_le (axisStart_mono hy)⟩

theorem grid_blocks (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) :
    GroupOrder.blockOf (partition H hN) = ReviewSlide.block L d K := rfl

/-- The same β works for the two coordinate directions. Its value is
fixed by the S3 rectangle activity, with no condition on the last layer. -/
theorem sharp_pair (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) :
    GroupCost.SharpPairEstimate σ (partition H hN) d (beta (√(2*q d))) := by
  intro M i j R hr P hp hu coord hc hsep
  have hs : separate P := by
    rcases hc with rfl|rfl
    · exact Or.inl hsep
    · exact Or.inr hsep
  refine (measured_rates hσ H hN i j P hp (fun x => hu x.val x.property) hs hr).2.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity)

end
end Paper.RouteRectangles
