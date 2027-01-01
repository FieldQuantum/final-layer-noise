import Paper.DepthNumbers
import Mathlib.Tactic.Positivity

/-!
# Certified exponential estimates for the constants in S11

The fixed point recurrence starts with the tangent lower bound for the
exponential. Each iteration squares and rounds down. All finite comparisons
are performed by the kernel on natural numbers and rational numbers.
-/

set_option autoImplicit false

namespace Paper.DepthCount

open Paper.DepthNumbers

private def scale : ℕ := 10 ^ 52

private def squares (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => (squares a n) ^ 2 / scale

private theorem squares_bound (a : ℕ) {t : ℝ} (ha : (a : ℝ) / scale ≤ Real.exp t)
    (n : ℕ) : (squares a n : ℝ) / scale ≤ Real.exp (2 ^ n * t) := by
  have hs : (0 : ℝ) < scale := by unfold scale; positivity
  induction n with
  | zero => simpa [squares] using ha
  | succ n ih =>
    rw [squares, pow_succ (2 : ℝ) n, mul_right_comm, mul_two, Real.exp_add, ← sq]
    refine le_trans (div_le_div_of_nonneg_right Nat.cast_div_le hs.le) ?_
    rw [Nat.cast_pow, div_div, ← sq, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) ih 2

/-- A lower enclosure accurate to over 20 decimal places for the arguments used here. -/
def expLower (x : ℚ) : ℚ :=
  (squares ⌊(x / 2 ^ 80 + 1) * scale⌋₊ 80 : ℚ) / scale

theorem expLower_le {x : ℚ} (hx : -1 ≤ x) : (expLower x : ℝ) ≤ Real.exp (x : ℝ) := by
  have hs : (0 : ℝ) < scale := by unfold scale; positivity
  have hp : 0 ≤ (x / 2 ^ 80 + 1) * scale := by
    apply mul_nonneg _ (by positivity)
    linarith
  have hf := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le hp)
  push_cast at hf
  have hu := (div_le_iff₀ hs).mpr hf
  have he := squares_bound _ (hu.trans (Real.add_one_le_exp _)) 80
  rw [mul_div_cancel₀ _ (by positivity)] at he
  unfold expLower
  push_cast
  exact he

theorem lt_exp_cert {x q : ℚ} (h : -1 ≤ x ∧ q < expLower x) :
    (q : ℝ) < Real.exp (x : ℝ) :=
  ((Rat.cast_lt (K := ℝ)).mpr h.2).trans_le (expLower_le h.1)

theorem exp_neg_lt_cert {x q : ℚ} (h : -1 ≤ x ∧ 0 < q ∧ 1 / q < expLower x) :
    Real.exp (-(x : ℝ)) < (q : ℝ) := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) ((Rat.cast_pos).mpr h.2.1)]
  simpa using lt_exp_cert (x := x) (q := 1 / q) ⟨h.1, h.2.2⟩

theorem log_two_upper : Real.log 2 < 693147180559945309418 / 10 ^ 21 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr
  have h := lt_exp_cert (x := 693147180559945309418 / 10 ^ 21) (q := 2) (by decide +kernel)
  push_cast at h
  exact h

theorem log_five_four_lower : (223143551 : ℝ) / 10 ^ 9 < Real.log (5 / 4) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5 / 4)).mpr
  have h := exp_neg_lt_cert (x := -(223143551 / 10 ^ 9)) (q := 5 / 4) (by decide +kernel)
  push_cast at h
  simpa only [neg_neg] using h

theorem log_four_three_upper : Real.log (4 / 3) < 287683 / 10 ^ 6 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4 / 3)).mpr
  have h := lt_exp_cert (x := 287683 / 10 ^ 6) (q := 4 / 3) (by decide +kernel)
  push_cast at h
  exact h

theorem kappa_pos : 0 < (κ : ℝ) := by unfold κ; norm_num

theorem twice_kappa_lt : 2 * (κ : ℝ) < Real.log (5 / 4) := by
  refine lt_trans ?_ log_five_four_lower
  unfold κ
  norm_num

theorem initial_cost : Real.log (4 / 3) + (κ : ℝ) < 361 / 1000 := by
  unfold κ
  push_cast
  linarith only [log_four_three_upper]

/-- The moment of one fair bit. -/
noncomputable def fairMoment (z : ℝ) : ℝ := (1 + Real.exp z) / 2

theorem fairMoment_pos (z : ℝ) : 0 < fairMoment z := by
  unfold fairMoment
  positivity

theorem fairMoment_ge_one {z : ℝ} (hz : 0 ≤ z) : 1 ≤ fairMoment z := by
  have h := Real.one_le_exp_iff.mpr hz
  unfold fairMoment
  linarith only [h]

theorem fresh_cost : Real.log (4 / 3) + Real.log (fairMoment (2 * (κ : ℝ))) <
    364 / 1000 := by
  have he := exp_neg_lt_cert (x := -(2 * κ)) (q := 11563 / 10000) (by decide +kernel)
  push_cast at he
  rw [neg_neg] at he
  have hu : Real.log (fairMoment (2 * (κ : ℝ))) < 76 / 1000 := by
    apply (Real.log_lt_iff_lt_exp (fairMoment_pos _)).mpr
    have hl := lt_exp_cert (x := 76 / 1000) (q := 21563 / 20000) (by decide +kernel)
    push_cast at hl
    unfold fairMoment
    linarith only [he, hl]
  linarith only [hu, log_four_three_upper]

/-- The strict slack in the tilted one-step comparison, with no decimal
approximation hypotheses. -/
theorem tilt_slack :
    912 / 10 ^ 7 < Real.log (5 / 4) - 4 * (κ : ℝ) -
      Real.log (fairMoment (-(4 * (κ : ℝ)))) / 2 := by
  have he := exp_neg_lt_cert (x := 4 * κ) (q := 7479643221 / 10 ^ 10) (by decide +kernel)
  push_cast at he
  have hu : Real.log (fairMoment (-(4 * (κ : ℝ)))) < -(134695314 / 10 ^ 9) := by
    apply (Real.log_lt_iff_lt_exp (fairMoment_pos _)).mpr
    have hl := lt_exp_cert (x := -(134695314 / 10 ^ 9)) (q := 8739821611 / 10 ^ 10)
      (by decide +kernel)
    push_cast at hl
    unfold fairMoment
    linarith only [he, hl]
  have hk : (κ : ℝ) = 363 / 5000 := by unfold κ; norm_num
  linarith only [hu, log_five_four_lower, hk]

end Paper.DepthCount
