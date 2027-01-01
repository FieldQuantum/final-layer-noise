import Paper.WholeCostSum

/-!
# The uniform whole-block bound of SM S4

The triangle estimate has a distance cost with two site-count factors. If
`n exp(-w/(2D)) ≤ 1`, the first factor is absorbed by half the distance
exponent. The same condition absorbs the first group of reserved witnesses.
In the complementary case the prediction shift is at most two, which already
implies the desired estimate. Thus the result holds without a logarithmic
lower bound on the window.
-/

set_option autoImplicit false
namespace Paper.WholeCost

open Finset Real MeasureTheory
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.Sampler

noncomputable section

variable {L d w k : ℕ} {B C : Finset (Site L)} {i : Site L} {P Q : Labels}

theorem meanResidual_le_two (hBC : Disjoint B C) :
    meanResidual L d B C i ≤ 2 := by
  refine (integral_mono (integrable_residualNorm (d := d) B C i)
    (integrable_const (2:ℝ)) ?_).trans_eq ?_
  · intro U
    dsimp only
    have hp := circuitBorn_nonneg L d U
    rw [residualNorm_eq_prediction_diff hp hBC i]
    calc
      _ ≤ ∑ x, circuitBorn L d U x * 2 := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
        have ⟨h₁,h₂⟩ := condFalseOn_bounds hp (B ∪ C) i x
        have ⟨h₃,h₄⟩ := condFalseOn_bounds hp B i x
        unfold condSpinOn
        rw [abs_le]
        constructor <;> linarith
      _ = 2 := by rw [← Finset.sum_mul, circuitBorn_sum, one_mul]
  · simp

theorem long_distance (hwin : sites L * exp (-rate d*w) ≤ 1) :
    distance L d w ≤ 16 * exp 1 * exp 1 * exp (-rate d*w) := by
  have hN : (N_of_Ld L d : ℝ)^2 ≤ sites L := by
    rw [sites, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast (show N_of_Ld L d ≤ L from Nat.div_le_self _ _)) 2
  have hscale : rate d * w = (w:ℝ) / side d / 2 := by
    rw [rate, div_mul_eq_mul_div, one_mul, div_div, mul_comm (side d : ℝ)]
  have hs : -((w:ℝ) / side d - 1) = -rate d * w + (1 + -rate d * w) := by
    rw [neg_mul, hscale]
    ring
  have hN' := (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans hwin
  rw [distance, hs, exp_add, exp_add 1, ← mul_assoc ((N_of_Ld L d : ℝ)^2),
    mul_assoc (16 * exp 1) (exp 1)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hN') (by positivity)

theorem long_reserves (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) (hwin : sites L * exp (-rate d*w) ≤ 1) :
    sites L * discount ^ (outsideRows L d w k).card ≤ 1 := by
  let M := (outsideRows L d w k).card
  have hD : 0 < (side d : ℝ) := by exact_mod_cast side_pos hd
  have hscale : 3 * (w:ℝ) ≤ 2 * (side d : ℝ) * M := by
    have hM : L ≤ 2 * side d * M := complete_rows_lower hd hk hw hbig
    exact_mod_cast (show 3*w ≤ 2*side d*M by omega)
  have hq : rate d * w ≤ (M:ℝ) / 3 := by
    rw [rate, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hwin
  rw [discount_pow, exp_le_exp, neg_mul]
  change -(1:ℝ)/3 * M ≤ _
  linarith

private theorem coefficients (d : ℕ) :
    16 * exp 1 * exp 1 ≤ bound d ∧
    16 * exp 1 * (1 + (side d:ℝ)^2/(1-discount)) ≤ bound d := by
  have hpos := sub_pos.mpr discount_lt_one
  have hnn : 0 ≤ (side d:ℝ)^2/(1-discount) := by positivity
  have hle : 16 * exp 1 * (exp 1 + 1 + (side d:ℝ)^2/(1-discount)) ≤ bound d :=
    le_add_of_nonneg_left (by norm_num)
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hle
  · exact (mul_le_mul_of_nonneg_left (by linarith [exp_pos 1]) (by positivity)).trans hle

/-- Whole-block bound at a depth with the concrete two-point estimates.
The surviving set C is arbitrary. The blocks in P have different rows and
those in Q have different columns. Only these two separate forms of
injectivity are required. -/
theorem whole_at (hd : 1 ≤ d) (hp : PairEstimate d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual L d B C i ≤ bound d * (sites L * exp (-rate d*w) +
      discount^(P.card + Q.card)) := by
  have hN := grid_nonempty hd hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  have hv := discount_pos
  rcases le_total 1 (sites L * exp (-rate d*w)) with hshort | hwin
  · have hBC : Disjoint B C := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact not_lt_of_ge (hB x (mem_insert_of_mem hx)).1 (mem_filter.mp (hC hy)).2
    exact (meanResidual_le_two hBC).trans ((bound_two d).trans
      (le_mul_of_one_le_right (bound_nonneg d)
        (hshort.trans (le_add_of_nonneg_right (by positivity)))))
  have hsites : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hs
  have hres := (mul_le_mul_of_nonneg_right hsites (pow_nonneg hv.le _)).trans
    (long_reserves hd hk hw hbig hwin)
  have hdist := mul_le_mul hsites (long_distance hwin) (distance_nonneg _ _ _)
    (Nat.cast_nonneg _)
  obtain ⟨hc₁,hc₂⟩ := coefficients d
  refine (sum_reveals hd hN hp hi hB hC hP hQ).trans ?_
  rw [mul_add (bound d)]
  apply add_le_add
  · refine hdist.trans ?_
    rw [mul_left_comm (sites L) (16 * exp 1 * exp 1)]
    exact mul_le_mul_of_nonneg_right hc₁ (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
  · refine (mul_le_mul_of_nonneg_left (add_le_add hres le_rfl) (by positivity)).trans ?_
    rw [mul_right_comm (16 * exp 1)]
    exact mul_le_mul_of_nonneg_right hc₂ (pow_nonneg hv.le _)

/-- The SM S4 estimate, uniform in the choice of retained prefix T,
old outcomes C and prescribed unread blocks. -/
theorem whole :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4*w ≤ L → 12*side d ≤ L →
      ∀ (T C : Finset (Site L)) (i : Site L) (P Q : Labels),
      C ⊆ oldRegion L d w (blockOf L d i).1 →
      Holes d (insert i (blockWindow T d w i ∪ C)) P Prod.fst →
      Holes d (insert i (blockWindow T d w i ∪ C)) Q Prod.snd →
      meanResidual L d (blockWindow T d w i) C i ≤
        bound d * (sites L * exp (-rate d*w) + discount^(P.card + Q.card)) := by
  obtain ⟨d₀, hd₀, hall⟩ := pair_estimate
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd L w hw hbig T C i P Q hC hP hQ
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  exact whole_at hd1 (hall d hd) hw hbig (not_mem_blockWindow hd1 hN T w i)
    (blockWindow_strip hd1 hN T w i) hC hP hQ

end
end Paper.WholeCost
