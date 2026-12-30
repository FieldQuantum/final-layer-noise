import Paper.AllToAllHolder

/-! # Converting the two ceilings to a single logarithmic depth

Here all logarithms are natural. The elementary estimates keep explicit
slack for both integer roundings, including the smallest even register. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Real
noncomputable section

theorem log_two_three_quarters : log 2 ≤ 3/4 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  calc
    (2 : ℝ) ≤ (3/20 + 1 : ℝ)^5 := by norm_num
    _ ≤ exp (3/20)^5 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
    _ = exp (3/4) := by rw [← exp_nat_mul]; norm_num

theorem polishing_log_lower : 1/10 ≤ log (10/9) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)
  rw [show (10/9:ℝ) = (9/10)⁻¹ by norm_num,log_inv]
  linarith

theorem crossExponent_lower : 1/15 ≤ crossExponent := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)
  have hb : crossBase^2 = 9/10 := sq_sqrt (by norm_num)
  rw [← hb,log_pow] at h
  rw [crossExponent,le_div_iff₀ (log_pos (by norm_num))]
  norm_num at h
  linarith [log_two_three_quarters]

theorem massCap_bounds : 0 ≤ log massCap ∧ log massCap ≤ 1/3 + 15 * log 2 := by
  obtain ⟨ha,_⟩ := crossExponent_bounds
  have ht : 0 < log 2 := log_pos (by norm_num)
  rw [massCap,log_exp]
  refine ⟨add_nonneg (log_nonneg (by norm_num)) (div_nonneg ht.le ha.le),add_le_add ?_ ?_⟩
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  rw [div_le_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_left crossExponent_lower ht.le]

theorem sufficientDepth_le_log {n : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1/2) :
    (sufficientDepth n ε : ℝ) ≤ 100 * log ((n : ℝ) / ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₂ := log_le_log (by norm_num) hn'
  have hnlog : 0 ≤ log (n:ℝ) := by linarith [log_two_lower]
  have hεlog : log ε ≤ -log 2 := by
    simpa only [one_div,log_inv] using log_le_log hε hε'.le
  have ht : log n / crossExponent ≤ 15 * log n := by
    rw [div_le_iff₀ crossExponent_bounds.1]
    linarith [mul_le_mul_of_nonneg_left crossExponent_lower hnlog]
  have htm := Nat.ceil_lt_add_one (div_nonneg hnlog crossExponent_bounds.1.le)
  have hcap : log (massCap / ε^2) = log massCap - 2*log ε := by
    rw [log_div (show massCap ≠ 0 from (exp_pos _).ne') (by positivity),log_pow]
    norm_num
  have hl : 0 ≤ log (massCap / ε^2) := by linarith [massCap_bounds.1,log_two_lower]
  have hs : log (massCap / ε^2) / log (10/9) ≤ 10 * log (massCap / ε^2) := by
    rw [div_le_iff₀ (log_pos (by norm_num))]
    linarith [mul_le_mul_of_nonneg_left polishing_log_lower hl]
  have hsm := Nat.ceil_lt_add_one
    (div_nonneg hl (log_nonneg (by norm_num : (1:ℝ) ≤ 10/9)))
  rw [sufficientDepth,Nat.cast_add,log_div hn₀.ne' hε.ne']
  linarith [log_two_lower,massCap_bounds.2]

end
end Paper.AllToAll
