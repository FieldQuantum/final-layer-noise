import Paper.Seeded.ArxivTwo
import Paper.Seeded.SpecialRefined

/-!
# The two error estimates in a common SU(4) model

ArXiv Methods, 'eq:main' and 'eq:refined', and SM 'sm:thm:retained'.
The same constants work for the two pre-rounding estimates below. The
basic inequality follows by weakening the refined one. This also gives
a separate check of the threshold in the first informal theorem.
-/

set_option autoImplicit false
namespace Paper.Seeded.ArxivBounds
open Real MeasureTheory
open Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete Paper.Seeded.AdaptiveWindow Paper.Seeded.SpecialHaar
open Paper.Seeded.SpecialRefined
noncomputable section

/-- Only the first exponential of the stronger estimate carries n. -/
theorem compare {C n a b : ℝ} (hC : 0 ≤ C) (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C * (n*a + b) ≤ C * n^3 * (a + b) := by
  have h : n ≤ n^3 := by
    simpa using pow_le_pow_right₀ hn (show 1 ≤ (3:ℕ) by decide)
  rw [mul_assoc, mul_add (n^3)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h ha) (le_mul_of_one_le_left hb (hn.trans h))) hC

/-- Both integrals are with respect to the same SU(4) measure. The middle
inequality includes the actual mean TV error on retained sites. -/
theorem both :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      let n : ℝ := ↑(L*L)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let E := ∫ U, retainedTV L d w γ U ∂μ
      let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
      Integrable (filledTV L d w γ) μ ∧ Integrable (retainedTV L d w γ) μ ∧
      (∫ U, filledTV L d w γ U ∂μ) ≤ E ∧ E ≤ sharp ∧
      sharp ≤ C * n^3 * (exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨d₀,h₀,h⟩ := refined
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,hr⟩ := h d hd
  refine ⟨c,C,hc,hC,?_⟩
  intro L w γ hL hw hg hg' n μ E sharp
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ L*L by nlinarith)
  exact ⟨(filled_transfer L d w γ hg hg').1, (retained_transfer L d w γ).1,
    filled_le_retained L d w γ hg hg', hr L w γ hL hw hg hg',
    compare hC.le hn (exp_pos _).le (exp_pos _).le⟩

/-- Theorem 1, encoded output at the basic rate K log(n/ε), including
the fallback to full history. This statement does not bound runtime. -/
theorem basic_accuracy :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1), K * log (↑(L*L)/ε) ≤ ↑(L*L) * γ →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := FinitePrecision.coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let N := depolarizingChannel γ hg hg'
      Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := ArxivTwo.depolarizing
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L ε γ hL he he' hg hg' hr
  have hn : (2:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 2 ≤ L*L by nlinarith)
  have hl := log_le_log (show 0 < 2/ε by positivity) (div_le_div_of_nonneg_right hn he.le)
  exact ha L ε γ hL he he' hg hg' ((mul_le_mul_of_nonneg_left hl hK.le).trans hr)

end
end Paper.Seeded.ArxivBounds
