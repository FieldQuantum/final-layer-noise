import Paper.ReviewBandchainKernel
import Paper.CycleCircuitHole

/-!
# The literal S3 grid as an admissible partition for S2

Use a single interval on a small lattice and otherwise group K of
the consecutive balanced intervals on each physical axis. This puts
both cases of the coarse-count convention in one sampler theorem.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Sampler Paper.Circuit Paper.CycleCircuit Paper.CoarseGrid
noncomputable section

variable {L d : ℕ}

theorem small_width (hd : 1 ≤ d) (hN : ¬ 2 ≤ N_of_Ld L d) :
    L < 40 * d * K_of_d d := by
  have hK := K_of_d_pos hd
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 20*d*K_of_d d)).mp
    (show L / (20*d*K_of_d d) < 2 from Nat.lt_of_not_ge hN)
  exact h.trans_eq (by ring)

def grouped (hL : 1 ≤ L) (hd : 1 ≤ d) :
    GroupOrder.Partition L (coarseCount L d) (40*d*K_of_d d) where
  cut _ k := if 2 ≤ N_of_Ld L d then
      axisStart L (N_of_Ld L d * K_of_d d) (k * K_of_d d)
    else if k = 0 then 0 else L
  loc _ x := if 2 ≤ N_of_Ld L d then
      axisIndex L (N_of_Ld L d * K_of_d d) x / K_of_d d
    else 0
  positive := Nat.mul_pos (Nat.mul_pos (by decide) hd) (K_of_d_pos hd)
  start _ := by simp [axisStart_zero]
  finish _ := by
    by_cases hN : 2 ≤ N_of_Ld L d
    · have h : 1 ≤ N_of_Ld L d := by omega
      rw [if_pos hN,coarseCount,max_eq_right h,axisStart_end (Nat.mul_pos h (K_of_d_pos hd))]
    · simp [hN,coarseCount,max_eq_left (show N_of_Ld L d ≤ 1 by omega)]
  width _ i hi := by
    by_cases hN : 2 ≤ N_of_Ld L d
    · have h : 1 ≤ N_of_Ld L d := by omega
      let M := N_of_Ld L d * K_of_d d
      have hK := K_of_d_pos hd
      have hq : 0 < L / M := (Nat.mul_pos (by decide) hd).trans_le (cell_width_bounds hd h).1
      have hij : i*K_of_d d ≤ (i+1)*K_of_d d := Nat.mul_le_mul_right _ (Nat.le_succ i)
      have hl := axisStart_gap_ge (L := L) (M := M) hij
      have hu := axisStart_gap_le (L := L) (M := M) hij
      have he : (i+1)*K_of_d d - i*K_of_d d = K_of_d d := by
        rw [Nat.succ_mul,Nat.add_sub_cancel_left]
      rw [he] at hl hu
      have hl' := (Nat.mul_pos hK hq).trans_le hl
      have hu' : axisStart L M ((i+1)*K_of_d d) - axisStart L M (i*K_of_d d) ≤
          40*d*K_of_d d := hu.trans ((Nat.mul_le_mul_left _ (cell_width_bounds hd h).2).trans_eq
          (Nat.mul_comm _ _))
      rw [if_pos hN,if_pos hN]
      unfold M at *
      omega
    · have hs := small_width hd hN
      have hi0 : i = 0 := by unfold coarseCount at hi; omega
      subst i
      simp [hN]
      omega
  locate _ x hx := by
    by_cases hN : 2 ≤ N_of_Ld L d
    · have h : 1 ≤ N_of_Ld L d := by omega
      have hK := K_of_d_pos hd
      have hM := Nat.mul_pos h hK
      have hq := (Nat.mul_pos (by decide : 0 < 20) hd).trans_le (cell_width_bounds hd h).1
      have hs := axisIndex_spec hM hq hx
      let y := axisIndex L (N_of_Ld L d * K_of_d d) x
      have hy : y < (y / K_of_d d + 1) * K_of_d d :=
        (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
      simp only [if_pos hN,coarseCount,max_eq_right h]
      exact ⟨(Nat.div_lt_iff_lt_mul hK).mpr (axisIndex_lt hM hq hx),
        (axisStart_mono (Nat.div_mul_le_self y _)).trans hs.1,
        hs.2.trans_le (axisStart_mono hy)⟩
    · simp [hN,coarseCount,hx]

theorem grouped_block (hL : 1 ≤ L) (hd : 1 ≤ d) (i : Site L) :
    GroupOrder.blockOf (grouped hL hd) i = coarseBlock L d i := by
  by_cases hN : 2 ≤ N_of_Ld L d <;>
    simp [coarseBlock,GroupOrder.blockOf,grouped,hN,blockOf,cellOf]

theorem coarse_cap (hL : 1 ≤ L) (hd : 1 ≤ d) (v : Point) :
    (univ.filter fun i : Site L => coarseBlock L d i = v).card ≤ (40*d*K_of_d d)^2 := by
  simpa only [GroupOrder.blockSites,grouped_block] using
    GroupOrder.blockSites_card_le (grouped hL hd) v

/-- S6c on the exact coarse grid of S3, including the one-block case. -/
theorem grouped_tv (hL : 1 ≤ L) (hd : 1 ≤ d) {p : (Site L → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    let P := grouped hL hd
    tv (marginalDist p T) (rowSampler p T w) ≤
      (∑ i, if i ∈ T then GroupChain.blockShift p T P w i +
        GroupChain.rowShift p T P w i else 0) / 2 :=
  site_sum _ hp hs T w

end
end Paper.ReviewBandchain
