import Paper.Seeded.ProductSampler
import Paper.Seeded.ObservableMean

/-!
# Product-basis observables (arXiv SM sm:obsprop and cor:diagonal)

The target is the expectation of the diagonal eigenvalue function under
the joint POVM in the specified basis. 'mae' and 'roundedMAE' are sums
over independent output tuples at a fixed circuit, including sampling
variation. The outer integral averages the absolute error over circuits.
-/

set_option autoImplicit false
namespace Paper.Seeded.ArxivObservable

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete Paper.Seeded.GatePrecision Paper.Seeded.FinitePrecision
open Paper.Seeded.AdaptiveWindow Paper.Seeded.SpecialHaar Paper.Seeded.ProductEffects Paper.Seeded.ProductSampler
open Paper.Seeded.ObservableMean
noncomputable section
variable {d L : ℕ} {K ε g : ℝ}

/-- The estimator and its variant with rounded eigenvalue evaluations.
The supplied g is allowed to be any common lower bound on local rates. -/
theorem estimate_at (hd : 2 ≤ d) (ha : PhaseReady.Ready d K)
    (M : Site L → QubitChannel) (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hle : ∀ i, g ≤ gammaEff (M i))
    (hr : K * log (2/ε) ≤ ↑(L*L) * g) (f : (Site L → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    let μ := circuitSU (Fin (circuitEdges L d).length)
    let p := target (d:=d) M
    let q := sampler M hL hd g w b
    let F := fun U => mae ⌈1/ε^2⌉₊ (p U) (q U) f
    Integrable F μ ∧ (∫ U, F U ∂μ) ≤ 3*ε ∧
      ∀ f' : (Site L → Bool) → ℝ, (∀ x, |f' x - f x| ≤ ε/2) →
      let G := fun U => roundedMAE ⌈4/ε^2⌉₊ (p U) (q U) f f'
      Integrable G μ ∧ (∫ U, G U ∂μ) ≤ 3*ε := by
  intro w b μ p q F
  obtain ⟨⟨hp,hs,hmp⟩,⟨hq,ht,hmq⟩⟩ := laws M hL hd hg hg' hle w b
  have hTV := (sampling_at hd ha M hL he he' hg hg' hle hr).2
  obtain ⟨hi,hb⟩ := integral_bound μ hp hs hq ht hmp hmq hf he hTV
  exact ⟨hi,hb,fun _ h => integral_rounded_bound μ hp hs hq ht hmp hmq hf he hTV h⟩

/-- SM Proposition 'sm:obsprop'. Any site-dependent choice of channels
and fixed output bases is allowed. The evaluation may itself be inexact. -/
theorem estimate :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (N : Site L → QubitChannel) (W : Site L → Gate Qubit)
        (ε : ℝ), 0 < ε → ε ≤ 1 →
      let M := fun i => postRotate (N i) (W i)
      let g := minRate M
      K * log (2/ε) ≤ ↑(L*L) * g →
      ∀ f : (Site L → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let p := target (d:=d) M
      let q := sampler M hL hd g w b
      let F := fun U => mae ⌈1/ε^2⌉₊ (p U) (q U) f
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ 3*ε ∧
        ∀ f' : (Site L → Bool) → ℝ, (∀ x, |f' x - f x| ≤ ε/2) →
        let G := fun U => roundedMAE ⌈4/ε^2⌉₊ (p U) (q U) f f'
        Integrable G μ ∧ (∫ U, G U ∂μ) ≤ 3*ε := by
  obtain ⟨d₀,h₀,h⟩ := PhaseReady.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L hL N W ε he he' M g hr f hf
  obtain ⟨hg,hg',hle⟩ := min_spec M
  exact ⟨by omega, estimate_at (by omega) ha M hL he he' hg hg' hle hr f hf⟩

theorem estimation_rate (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1) :
    K * log (2/(ε/3)) ≤ 3*K * log (2/ε) := by
  have h : 2/(ε/3) ≤ (2/ε)^3 := by
    have hs := pow_le_one₀ he.le he' (n:=2)
    rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ he (pow_pos he _)]
    nlinarith [mul_le_mul_of_nonneg_right hs he.le]
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  push_cast at hl
  exact (mul_le_mul_of_nonneg_left hl hK.le).trans_eq (by ring)

/-- Corollary 'cor:diagonal'. At target ε use the product sampler at
ε/3. The same sufficient rate works for every fixed product basis. -/
theorem diagonal :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (W : Site L → Gate Qubit) (ε γ : ℝ),
      0 < ε → ε ≤ 1 → ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      3*K * log (2/ε) ≤ ↑(L*L) * γ →
      ∀ f : (Site L → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      let δ := ε/3
      let M := fun i => postRotate (depolarizingChannel γ hg hg') (W i)
      let w := window L (K * log (2 * ↑(L*L) / δ))
      let b := coinBits (L*L) (δ/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let p := target (d:=d) M
      let q := sampler M hL hd γ w b
      let F := fun U => mae ⌈1/δ^2⌉₊ (p U) (q U) f
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε ∧
        ∀ f' : (Site L → Bool) → ℝ, (∀ x, |f' x - f x| ≤ δ/2) →
        let G := fun U => roundedMAE ⌈4/δ^2⌉₊ (p U) (q U) f f'
        Integrable G μ ∧ (∫ U, G U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := PhaseReady.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨K,hK,ha⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L hL W ε γ he he' hg hg' hr f hf δ M w b μ
  have hle : ∀ i, γ ≤ gammaEff (M i) := fun i => (post_depolarizing hg hg' (W i)).ge
  have ht := estimate_at hd2 ha M hL (show 0 < ε/3 by positivity) (by linarith)
    hg hg' hle ((estimation_rate hK he he').trans hr) f hf
  dsimp only at ht
  rw [show 3 * (ε/3) = ε by ring] at ht
  exact ⟨hd2,ht⟩

end
end Paper.Seeded.ArxivObservable
