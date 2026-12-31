import Paper.Seeded.BandIncrement
import Paper.Seeded.BandGeometry

/-!
# The physical-row comparison of the band argument

ArXiv SM `sm:bands`. Every extra site of the enlarged window precedes the
target by more than w physical rows. The b complete past rows and f future
rows are unread for the entire comparison. Their contribution is bounded
using b + f ≥ L / (2D). A polynomial prefactor is retained only on the
window-width exponential, whose rate can be reduced in the final TV bound.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandRow

open Finset Real FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.Sampler Paper.Seeded.SingleSiteConcrete
open Paper.Seeded.BandGeometry Paper.Seeded.BandColumns Paper.Seeded.BandIncrement

noncomputable section

private lemma row_scale {n N c M W : ℝ}
    (hn : 1 ≤ n) (hc : c ≤ n) (hN : N^2 ≤ n) (hm : W ≤ M) :
    c * (16 * exp 1 * (N^2 * exp (1-W) + exp (-M))) ≤
      (16 * exp 1 * (exp 1 + 1)) * (n^2 * exp (-W)) := by
  have h₁ : N^2 * exp (1-W) ≤ n * (exp 1 * exp (-W)) := by
    rw [sub_eq_add_neg, exp_add]
    exact mul_le_mul_of_nonneg_right hN (by positivity)
  have h₂ : exp (-M) ≤ n * exp (-W) :=
    (exp_le_exp.mpr (neg_le_neg hm)).trans (le_mul_of_one_le_left (exp_pos _).le hn)
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
    (by positivity) hn₀).trans_eq ?_
  ring

variable {L d w : ℕ}

/-- The row-comparison prediction error for any fixed set of retained sites.
The same bound holds independently of which retained mask was sampled. -/
theorem row_bound (pair : PairBound d) (hd : 1 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (T : Finset (Site L)) (i : Site L) :
    meanResidual L d (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i ≤
      (16 * exp 1 * (exp 1 + 1)) * ((↑(L*L) : ℝ)^2 * exp (-(1 / (D d : ℝ)) * w)) := by
  let B := retainedWindow T w i
  let C := (T ∩ rowPrefix d w i) \ B
  let M := pastCount d w i + futureCount d i
  have hN := blocks_pos hd hL
  have hBC : B ∪ C = T ∩ rowPrefix d w i :=
    union_sdiff_of_subset (retainedWindow_subset_rowPrefix hd hN T w i)
  have hi : i ∉ B ∪ C := by
    rw [hBC]
    exact fun h => not_mem_pastOf i (rowPrefix_subset_pastOf hd hN w i (mem_inter.mp h).2)
  have hold : C ⊆ oldOf w i := row_reveal_subset_oldOf hd hN T w i
  have hm : M ≤ unreadCount (unread d (insert i (B ∪ C))) := by
    rw [hBC]
    exact (row_rows_unread hd hN
      (insert_subset_insert i (inter_subset_right (s₁ := T) (s₂ := rowPrefix d w i)))).trans
        (le_max_left _ _)
  have bound := residual_initial pair hd hN (disjoint_sdiff_self_right : Disjoint B C)
    hi hold hm
  have hD : (D d : ℝ) = 40 * (d : ℝ) * K_of_d d := by simp [D]
  have he : -(1 / (D d : ℝ)) * w = -((w : ℝ) / D d) := by ring
  rw [← hD] at bound
  rw [he]
  refine bound.trans (row_scale ?_ ?_ ?_ ?_)
  · have hp := D_pos hd
    have hl : 1 ≤ L := by omega
    exact_mod_cast (one_le_mul_of_one_le_of_one_le hl hl)
  · have h : C.card ≤ L * L := (card_le_univ C).trans_eq (by simp [Site])
    exact_mod_cast h
  · have h : N_of_Ld L d ≤ L := Nat.div_le_self _ _
    rw [sq]
    exact_mod_cast Nat.mul_le_mul h h
  · have hp : 0 < (D d : ℝ) := by exact_mod_cast D_pos hd
    have hw' : (w : ℝ) * 2 ≤ L := by exact_mod_cast (show w * 2 ≤ L by omega)
    dsimp only [M]
    rw [Nat.cast_add]
    refine le_trans ?_ (complete_rows_real hd hL hw i).2
    rw [div_le_div_iff₀ hp (by positivity)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw' hp.le

end
end Paper.Seeded.BandRow
