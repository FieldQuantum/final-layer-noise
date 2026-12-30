import Paper.GroupCostSum

/-! Whole groups for a general partition. In the long-window case
one site-count factor is absorbed by the distance exponential, and
the first batch of reveals has enough reserves for the same absorption.
The short-window case follows from the bounded range of the spin. -/

set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real MeasureTheory
open FinalLayer hiding rate
open Paper.Circuit Paper.CoarseGrid Paper.GroupOrder Paper.BandClosure
open Paper.CycleCircuit Paper.Sampler
noncomputable section

variable {L N D d w k : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D}
  {B C : Finset (Site L)} {i : Site L} {P Q : Labels}

theorem meanResidual_le_two (hBC : Disjoint B C) :
    meanResidual σ L d B C i ≤ 2 := by
  refine (integral_mono (integrable_residualNorm (σ := σ) (d := d) B C i)
    (integrable_const (2:ℝ)) ?_).trans_eq ?_
  · intro U
    dsimp only
    have hp := born_nonneg σ L d U
    rw [residualNorm_eq_prediction_diff hp hBC i]
    calc
      _ ≤ ∑ x, born σ L d U x * 2 := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
        have ⟨h₁,h₂⟩ := condFalseOn_bounds hp (B ∪ C) i x
        have ⟨h₃,h₄⟩ := condFalseOn_bounds hp B i x
        unfold condSpinOn
        rw [abs_le]
        constructor <;> linarith
      _ = 2 := by rw [← Finset.sum_mul, born_sum σ L d U, one_mul]
  · simp

theorem long_distance (G : Partition L N D) (hwin : sites L * exp (-rate D*w) ≤ 1) :
    distance N D w ≤ 144 * exp 1 * exp 1 * exp (-rate D*w) := by
  have hN : (N : ℝ)^2 ≤ sites L := by
    rw [sites, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast (grid_bounds G).1) 2
  have hscale : rate D * w = (w:ℝ) / D / 2 := by
    rw [rate, div_mul_eq_mul_div, one_mul, div_div, mul_comm (D : ℝ)]
  have hs : -((w:ℝ) / D - 1) = -rate D * w + (1 + -rate D * w) := by
    rw [neg_mul, hscale]
    ring
  have hN' := (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans hwin
  rw [distance, hs, exp_add, exp_add 1, ← mul_assoc ((N : ℝ)^2),
    mul_assoc (144 * exp 1) (exp 1)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hN') (by positivity)

theorem long_reserves (G : Partition L N D) (hk : k < N)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hwin : sites L * exp (-rate D*w) ≤ 1) :
    sites L * discount ^ (outsideRows G w k).card ≤ 1 := by
  let M := (outsideRows G w k).card
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from G.positive)
  have hscale : 3 * (w:ℝ) ≤ 2 * (D : ℝ) * M := by
    have hM : L ≤ 2 * D * M := complete_rows_lower G hk hw hbig
    exact_mod_cast (show 3*w ≤ 2*D*M by omega)
  have hq : rate D * w ≤ (M:ℝ) / 3 := by
    rw [rate, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hwin
  rw [discount_pow, exp_le_exp, neg_mul]
  change -(1:ℝ)/3 * M ≤ _
  linarith

private theorem coefficients (D : ℕ) :
    144 * exp 1 * exp 1 ≤ bound D ∧
    144 * exp 1 * (1 + (D:ℝ)^2/(1-discount)) ≤ bound D := by
  have hpos := sub_pos.mpr discount_lt_one
  have hnn : 0 ≤ (D:ℝ)^2/(1-discount) := by positivity
  have hle : 144 * exp 1 * (exp 1 + 1 + (D:ℝ)^2/(1-discount)) ≤ bound D :=
    le_add_of_nonneg_left (by norm_num)
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hle
  · exact (mul_le_mul_of_nonneg_left (by linarith [exp_pos 1]) (by positivity)).trans hle

/-- Whole-block bound at a depth with the concrete two-point estimates.
The surviving set C is arbitrary. The blocks in P have different rows and
those in Q have different columns. Only these two separate forms of
injectivity are required. -/
theorem whole_at (hp : PairEstimate σ G d)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart G (blockOf G i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart G ((blockOf G i).1 + 1))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual σ L d B C i ≤ bound D * (sites L * exp (-rate D*w) +
      discount^(P.card + Q.card)) := by
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have hv := discount_pos
  rcases le_total 1 (sites L * exp (-rate D*w)) with hshort | hwin
  · have hBC : Disjoint B C := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact not_lt_of_ge (hB x (mem_insert_of_mem hx)).1 (mem_filter.mp (hC hy)).2
    exact (meanResidual_le_two hBC).trans ((bound_two D).trans
      (le_mul_of_one_le_right (bound_nonneg D)
        (hshort.trans (le_add_of_nonneg_right (by positivity)))))
  have hsites : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hs
  have hres := (mul_le_mul_of_nonneg_right hsites (pow_nonneg hv.le _)).trans
    (long_reserves G hk hw hbig hwin)
  have hdist := mul_le_mul hsites (long_distance G hwin) (distance_nonneg _ _ _)
    (Nat.cast_nonneg _)
  obtain ⟨hc₁,hc₂⟩ := coefficients D
  refine (sum_reveals hp hi hB hC hP hQ).trans ?_
  rw [mul_add (bound D)]
  apply add_le_add
  · refine hdist.trans ?_
    rw [mul_left_comm (sites L) (144 * exp 1 * exp 1)]
    exact mul_le_mul_of_nonneg_right hc₁ (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
  · refine (mul_le_mul_of_nonneg_left (add_le_add hres le_rfl) (by positivity)).trans ?_
    rw [mul_right_comm (144 * exp 1)]
    exact mul_le_mul_of_nonneg_right hc₂ (pow_nonneg hv.le _)

end
end Paper.GroupCost
