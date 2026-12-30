import Paper.LiteralScale
import Paper.DepthProofThreshold

/-!
# Main proof outline. The coarse and sharp loss budgets

State both versions on the mean over the product SU(4) circuit law
before rounding. The polynomial exponent can be chosen in advance.
The fixed-accuracy loss threshold has no dependence on the side length.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Rate
open Real MeasureTheory Paper.CycleCircuit Paper.DepthGeometry Paper.SpecialUnitary
noncomputable section

variable {n c C γ w : ℝ}

theorem cubic (hC : 0 ≤ C) (hn : 1 ≤ n) :
    C * (n*exp (-c*w) + exp (-c*(n*γ))) ≤
      C * n^3 * (exp (-c*w) + exp (-c*(n*γ))) := by
  rw [mul_assoc C, mul_add (n^3)]
  have h₁ : n ≤ n^3 := le_self_pow₀ hn (by decide)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
  · exact mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
  · exact le_mul_of_one_le_left (exp_pos _).le (hn.trans h₁)

private theorem logarithmic (hc : 0 < c) (hn : 0 < n) {x : ℝ} {k : ℕ}
    (hx : ((k:ℝ)/c) * log n ≤ x) : exp (-c*x) ≤ (n^k)⁻¹ := by
  rw [← exp_log (pow_pos hn k), ← exp_neg,exp_le_exp,neg_mul,neg_le_neg_iff,log_pow]
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hx
  rwa [mul_comm c]

theorem inverse (hC : 0 ≤ C) (hc : 0 < c) (hn : 0 < n)
    (k : ℕ) (hw : (↑(k+1:ℕ)/c) * log n ≤ w) (hg : ((k:ℝ)/c) * log n ≤ n*γ) :
    C * (n*exp (-c*w) + exp (-c*(n*γ))) ≤ 2*C*(n^k)⁻¹ := by
  have hx : n * exp (-c*w) ≤ (n^k)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (logarithmic hc hn hw) hn.le).trans_eq ?_
    rw [pow_succ,mul_inv,← mul_assoc,mul_comm n, mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
  exact (mul_le_mul_of_nonneg_left (add_le_add hx (logarithmic hc hn hg)) hC).trans_eq
    (by ring)

theorem fixed (hC : 0 < C) (hc : 0 < c) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε)
    (hw : log (2*C*n/ε)/c ≤ w) (hg : log (2*C/ε)/c ≤ n*γ) :
    C * (n*exp (-c*w) + exp (-c*(n*γ))) ≤ ε := by
  have h (a x : ℝ) (ha : 0 < a) (hx : log (a/ε)/c ≤ x) :
      a * exp (-c*x) ≤ ε := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv, div_le_iff₀ (exp_pos _),mul_comm ε]
    rw [← div_le_iff₀ hε, ← log_le_iff_le_exp (div_pos ha hε), mul_comm]
    exact (div_le_iff₀ hc).mp hx
  linarith only [h (2*C*n) w (by positivity) hw,h (2*C) (n*γ) (by positivity) hg]

theorem outline {d : ℕ} (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
        let μ := productHaar (Index σ L d)
        let f := fun A => retainedTV σ L d w γ (embed A)
        let n : ℝ := ↑(L*L)
        let e := ∫ A, f A ∂μ
        Integrable f μ ∧
        e ≤ C*n^3*(exp (-c*w) + exp (-c*(n*γ))) ∧
        (∀ k : ℕ, (↑(k+1:ℕ)/c)*log n ≤ w → ((k:ℝ)/c)*log n ≤ n*γ →
          e ≤ 2*C*(n^k)⁻¹) ∧
        (∀ ε : ℝ, 0 < ε → log (2*C*n/ε)/c ≤ w → log (2*C/ε)/c ≤ n*γ → e ≤ ε) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ L w γ hL hw hg hg'
  obtain ⟨hi,h⟩ := (H hσ).retained_ideal L w γ hL hw hg hg'
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L from Nat.mul_pos hL hL)
  exact ⟨hi, h.trans (cubic (zero_le_one.trans hC) hn),
    fun k h₁ h₂ => h.trans (inverse (zero_le_one.trans hC) hc (zero_lt_one.trans_le hn) k h₁ h₂),
    fun _ hε h₁ h₂ => h.trans
      (fixed (zero_lt_one.trans_le hC) hc (zero_lt_one.trans_le hn) hε h₁ h₂)⟩

end
end Paper.ReviewIterate.Rate
