import Paper.ShallowUniformOverlap
import Paper.OperationalUniformComparison

/-!
# A finite bound at depth ⌈log n / 10⌉
-/

set_option autoImplicit false

namespace Paper.ShallowUniform
open Filter Topology Real Paper.OperationalUniform
noncomputable section

/-- The same readout rate will be used at both depths. -/
def rate (n : ℕ) : Set.Icc (0:ℝ) 1 := by
  refine ⟨log n / n, div_nonneg (log_natCast_nonneg n) (by positivity), ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hp]
  linarith [log_le_sub_one_of_pos hp]

theorem budget (n : ℕ) : (n : ℝ) * (rate n : ℝ) = log n := by
  change (n : ℝ) * (log n / n) = log n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  field_simp

/-- Even after rounding the small logarithmic depth upwards, the
denominator 20^d grows at most as a constant times the square root. -/
theorem power_bound {n : ℕ} (hn : 1 ≤ n) :
    (20:ℝ)^logDepth (1/10) n ≤ 20 * √(n:ℝ) := by
  have h20 : log 20 ≤ 5 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    calc
      (20:ℝ) ≤ (1+1:ℝ)^5 := by norm_num
      _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
      _ = exp 5 := by rw [← exp_nat_mul]; norm_num
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hd := (logDepth_bounds (show (0:ℝ) ≤ 1/10 by norm_num) n).2
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (by positivity),log_sqrt hp.le]
  nlinarith [mul_le_mul_of_nonneg_left hd.le (log_nonneg (by norm_num : (1:ℝ) ≤ 20)),
    mul_le_mul_of_nonneg_left h20 (log_natCast_nonneg n)]

theorem exponent_bound {n : ℕ} (hn : 1 ≤ n) (hg : (rate n : ℝ) ≤ 1/2) :
    √(n:ℝ)/640 ≤ (n:ℝ)*(1-(rate n:ℝ))^2/(8*20^logDepth (1/10) n) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hsq : 1/4 ≤ (1-(rate n:ℝ))^2 := by nlinarith
  calc
    _ ≤ √(n:ℝ) * (8 * (20 * √(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (power_bound hn)
        (by norm_num)) (by positivity)
    _ = (n:ℝ) * 160 := by
      rw [show √(n:ℝ) * (8 * (20 * √(n:ℝ))) = (√(n:ℝ))^2 * 160 by ring,
        sq_sqrt (by positivity)]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)]

theorem shallow_bounds {n : ℕ} (he : Even n) (hn : 1 ≤ n) (hg : (rate n : ℝ) ≤ 1/2) :
    1 - exp (-(√(n:ℝ)/640)) ≤ completeError n (logDepth (1/10) n) (rate n) ∧
    completeError n (logDepth (1/10) n) (rate n) ≤ 1 := by
  have h := ensemble_bounds (V := Fin n) (by simpa using he) (logDepth (1/10) n)
    (rate n).property.1 (rate n).property.2
  rw [Fintype.card_fin] at h
  rw [completeError_eq]
  exact ⟨(sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (exponent_bound hn hg))) _).trans h.1,h.2⟩

end
end Paper.ShallowUniform
