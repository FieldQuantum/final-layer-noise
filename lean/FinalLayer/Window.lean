import FinalLayer.Bound

/-! Window selection and exponentiation of the strip estimate. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

theorem tail_budget {C c n ε x : ℝ}
    (hC : 0 < C) (hn : 0 < n) (hε : 0 < ε)
    (hx : log (4*C*n^3/ε) ≤ c*x) :
    C*n^3*exp (-c*x) ≤ ε/4 := by
  have he : 4*C*n^3/ε ≤ exp (c*x) := (log_le_iff_le_exp (by positivity)).mp hx
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ hε] at he
  linarith

theorem logarithmic_window {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ε w γ : ℝ, 2 ≤ n → 0 < ε → ε ≤ 1 →
      K*log (n/ε) ≤ w → K*log (n/ε) ≤ n*γ →
      C*n^3 * (exp (-c*w) + exp (-c*(n*γ))) ≤ ε/2 := by
  let t := log (max 1 (4*C)) / log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 ≤ t := div_nonneg (log_nonneg (le_max_left _ _)) h2.le
  let K := (3+t)/c
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro n ε w γ hn hε hε' hw hγ
  have hn0 : 0 < n := by linarith
  have hln : log 2 ≤ log (n/ε) := by
    apply log_le_log (by norm_num)
    rw [le_div_iff₀ hε]; linarith
  have hconst : log (4*C) ≤ t * log (n/ε) := by
    calc
      _ ≤ log (max 1 (4*C)) := log_le_log (by positivity) (le_max_right _ _)
      _ = t * log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hln ht
  have hsplit : log (4*C*n^3/ε) ≤ (3+t) * log (n/ε) := by
    rw [log_div (by positivity) hε.ne', log_mul (by positivity) (by positivity), log_pow]
    rw [log_div hn0.ne' hε.ne'] at hconst ⊢
    norm_num only [Nat.cast_ofNat]
    linarith [log_nonpos hε.le hε']
  have enough : ∀ x : ℝ, K * log (n/ε) ≤ x → C*n^3*exp (-c*x) ≤ ε/4 := by
    intro x hx
    apply tail_budget hC hn0 hε
    apply hsplit.trans
    have hk : c*K = 3+t := mul_div_cancel₀ _ hc.ne'
    rw [← hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx hc.le
  rw [mul_add]
  linarith [enough w hw, enough (n*γ) hγ]

theorem strip_radius {z L : ℝ} (hz : 0 ≤ z) :
    let w := (⌈z⌉₊ : ℝ)
    (if w ≤ L/4 then w else L) ≤ 4*(z+1) ∧ z ≤ w := by
  have hw := Nat.ceil_lt_add_one hz
  refine ⟨?_, Nat.le_ceil z⟩
  dsimp only
  split <;> linarith

theorem fixed_rate_radius {n γ K ε L : ℝ} (hγ : 0 < γ) (hL : L ≤ n)
    (hs : n*γ < K*log (n/ε)) : L < (K/γ) * log (n/ε) := by
  apply hL.trans_lt
  rw [div_mul_eq_mul_div, lt_div_iff₀ hγ]
  exact hs

theorem polynomial_cost {a b K w x : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hw : w ≤ K*log x + b) :
    exp (a*w) ≤ exp (a*b) * x^(a*K) := by
  rw [rpow_def_of_pos hx, ← exp_add, exp_le_exp]
  exact (mul_le_mul_of_nonneg_left hw ha).trans (le_of_eq (by ring))

end
end FinalLayer
