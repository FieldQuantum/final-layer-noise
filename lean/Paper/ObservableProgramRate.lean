import Paper.CyclePrecisionResult

/-!
# Accuracy transfer for estimation

The logarithmic rates are each stable after dividing the requested
accuracy by three and multiplying the rate constant by three. A singleton
has a direct sampler. The main-text rate involving log(n/ε) need not
transfer at n = 1, so that case is kept separate.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Real Paper.CyclePrecision
noncomputable section

variable {Z γ ε x : ℝ} {n L m : ℕ}

theorem log_third (hx : 2 ≤ x) (he : 0 < ε) (h1 : ε ≤ 1) :
    log (x / (ε/3)) ≤ 3 * log (x/ε) := by
  have h : 2 ≤ x / ε := (le_div_iff₀ he).mpr (by linarith)
  have hb : 3 ≤ (x / ε)^2 := by nlinarith
  have hu : x / (ε/3) ≤ (x/ε)^3 := by
    rw [show x / (ε/3) = 3 * (x/ε) by field_simp; ring, pow_succ]
    exact mul_le_mul_of_nonneg_right hb (by linarith)
  have hx' : 0 < x := by linarith
  have ht := log_le_log (by positivity) hu
  rw [log_pow] at ht
  norm_num at ht
  exact ht

theorem rate_third (hZ : 0 < Z) (hx : 2 ≤ x) (he : 0 < ε) (h1 : ε ≤ 1) :
    Z * log (x/(ε/3)) ≤ 3 * Z * log (x/ε) := by
  exact (mul_le_mul_of_nonneg_left (log_third hx he h1) hZ.le).trans_eq (by ring)

theorem sufficient_third (hZ : 0 < Z) (hn : 2 ≤ n) (he : 0 < ε) (h1 : ε ≤ 1)
    (hr : Sufficient (3*Z) n γ ε) : Sufficient Z n γ (ε/3) := by
  rcases hr with hr|hr
  · exact Or.inl ((rate_third hZ le_rfl he h1).trans hr)
  · exact Or.inr ((div_le_div_of_nonneg_right
      (rate_third hZ (show 2 ≤ (n:ℝ) by exact_mod_cast hn) he h1)
      (Nat.cast_nonneg _)).trans hr)

theorem sufficient_third_grid (hZ : 0 < Z) (hL : 1 ≤ L) (he : 0 < ε) (h1 : ε ≤ 1)
    (hr : Sufficient (3*Z) (L*L) γ ε) :
    L = 1 ∨ Sufficient Z (L*L) γ (ε/3) := by
  by_cases hl : L = 1
  · exact Or.inl hl
  exact Or.inr (sufficient_third hZ (by nlinarith [show 2 ≤ L by omega]) he h1 hr)

theorem parameter_third (hm : 1 ≤ ε*m) :
    1 ≤ ε/3 * (↑(3*m:ℕ) : ℝ) := by
  push_cast
  linarith

theorem reciprocal_third (he : 0 < ε) (hm : 1 ≤ ε*m) :
    1 / (ε/3) ≤ (↑(3*m:ℕ) : ℝ) := by
  rw [div_le_iff₀ (by positivity : 0 < ε/3),mul_comm]
  exact parameter_third hm

theorem rounded_third (he : 0 < ε) (h1 : ε ≤ 1) :
    1 / (ε/3) ≤ ↑(3*⌈1/ε⌉₊ : ℕ) ∧ (↑(3*⌈1/ε⌉₊ : ℕ) : ℝ) ≤ 6/ε := by
  obtain ⟨hl,hu⟩ := inverse_parameter he h1
  refine ⟨reciprocal_third he hl, ?_⟩
  push_cast
  rw [show 6/ε = 3*(2/ε) by ring]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

end
end Paper.ObservableProgram
