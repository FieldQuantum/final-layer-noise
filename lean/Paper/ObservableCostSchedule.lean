import Paper.OracleInputParameters

/-!
# Integer choices for finite-precision observable estimation

M is an integer upper bound for the requested inverse accuracy. The
precision uses the same scalar schedule as the product-basis sampler. The
sample count is integral and dominates the finite-precision ceiling in S7.
-/
set_option autoImplicit false
namespace Paper.ObservableCost

def precision (n M : ℕ) := OracleInput.bits n (512*M)

def repetitions (M : ℕ) := 4*M^2

variable {n M : ℕ} {ε : ℝ}

theorem precision_le (hn : 1 ≤ n) (he : 0 < ε) (hM : 1/ε ≤ (M:ℝ)) :
    1 / (2 : ℝ)^(precision n M) ≤ ε/2 := by
  have hm : 1 ≤ ε * (↑(512*M : ℕ) : ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ he).mp
    exact hM.trans (by exact_mod_cast (show M ≤ 512*M by omega))
  refine le_trans ?_ (OracleInput.coin_budget n he hm)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 1 ≤ n*8 by omega)

theorem repetitions_le (he : 0 < ε) (hM : 1/ε ≤ (M:ℝ)) :
    4 / ε^2 ≤ (repetitions M : ℝ) := by
  have h := pow_le_pow_left₀ (by positivity) hM 2
  rw [div_pow, one_pow] at h
  simp only [repetitions, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [show 4 / ε^2 = 4 * (1 / ε^2) by ring]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem repetitions_ceil_le (he : 0 < ε) (hM : 1/ε ≤ (M:ℝ)) :
    ⌈4 / ε^2⌉₊ ≤ repetitions M :=
  Nat.ceil_le.mpr (repetitions_le he hM)

theorem repetitions_pos (he : 0 < ε) (hM : 1/ε ≤ (M:ℝ)) :
    0 < repetitions M := by
  exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < 4 / ε^2) (repetitions_le he hM)

end Paper.ObservableCost
