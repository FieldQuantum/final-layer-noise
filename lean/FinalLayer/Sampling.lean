import FinalLayer.Window
import FinalLayer.Hybrid
import FinalLayer.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The integrated sampling theorem, conditional on specified site inputs. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

open MeasureTheory

theorem integrate_hybrid {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {err : Ω → ℝ} {e : ℕ → Ω → ℝ} {n : ℕ}
    (hi : Integrable err ν) (he : ∀ i < n, Integrable (e i) ν)
    (H : ∀ u, err u ≤ (∑ i ∈ range n, e i u)/2) :
    (∫ u, err u ∂ν) ≤ (∑ i ∈ range n, ∫ u, e i u ∂ν)/2 := by
  have hs : ∀ i ∈ range n, Integrable (e i) ν := fun i h => he i (mem_range.mp h)
  have h := integral_mono hi ((integrable_finset_sum _ hs).div_const 2) H
  rw [integral_div, integral_finset_sum _ hs] at h
  exact h

theorem retained_and_filled {β lam η₀ ρ D B : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hη₀ : 0 < η₀) (hr : 0 < ρ) (hD : 0 < D) (hB : 0 < B) :
    ∃ η c K : ℝ, 0 < η ∧ η ≤ η₀ ∧ 0 < c ∧ 0 < K ∧
    ∀ (n N w h : ℕ) (γ : ℝ) (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω)
        [IsProbabilityMeasure ν] (S Y : Type*) [Fintype S] [Fintype Y]
        (X : S → Type*) [∀ s, Fintype (X s)]
        (μ : S → ℝ) (P : Ω → ∀ s, ℕ → X s → ℝ) (e : ℕ → Ω → S → ℝ)
        (fill : ∀ s, X s → Y → ℝ),
      0 ≤ γ → γ ≤ 1 → (w:ℝ) ≤ D*N → (n:ℝ) ≤ D*N^2 → ρ*N ≤ h →
      (∀ s, 0 ≤ μ s) → (∀ s, Stochastic (fill s)) →
      (∀ u s, ∀ i < n, PrefixChange (P u s i) (P u s (i+1)) (e i u s)) →
      let step := fun i u => ∑ s, μ s * e i u s
      let kept := fun u => ∑ s, μ s * tv (P u s 0) (P u s n)
      let out := fun u j => push μ (fun s => push (P u s j) (fill s))
      let noisy := fun u => tv (out u 0) (out u n)
      Integrable kept ν → Integrable noisy ν → (∀ i < n, Integrable (step i) ν) →
      (∀ i < n, SiteInput (B*(n:ℝ)^2) lam β η γ N w h (∫ u, step i u ∂ν)) →
      let err := ∫ u, kept u ∂ν
      (∫ u, noisy u ∂ν) ≤ err ∧
      err ≤ (3*B/2)*(n:ℝ)^3 * (exp (-c*w) + exp (-c*(n*γ))) ∧
      ∀ ε : ℝ, 2 ≤ (n:ℝ) → 0 < ε → ε ≤ 1 → K*log (n/ε) ≤ w →
        K*log (n/ε) ≤ n*γ → err ≤ ε/2 := by
  obtain ⟨η, c, hη, hη', hc, bound⟩ := conditional_sampling hβ hlam hη₀ hr hD
  obtain ⟨K, hK, budget⟩ := logarithmic_window (by positivity : 0 < 3*B/2) hc
  refine ⟨η, c, K, hη, hη', hc, hK, ?_⟩
  intro n N w h γ Ω _ ν _ S Y _ _ X _ μ P e fill h0 h1 hw hn hh hμ hfill hP
  intro step kept out noisy hkept hnoisy hstep H
  have hybrid := integrate_hybrid hkept hstep (fun u =>
    averaged_hybrid hμ n (P u) (fun i => e i u) (hP u))
  have hb := bound B γ _ n N w h (fun i => ∫ u, step i u ∂ν)
    hB.le h0 h1 hw hn hh hybrid H
  have transfer : noisy ≤ kept := fun u =>
    tv_readout hμ (fun s => P u s 0) (fun s => P u s n) fill hfill
  refine ⟨integral_mono hnoisy hkept transfer, hb, ?_⟩
  intro ε hn2 hε hε' hwin hcount
  exact hb.trans (budget n ε w γ hn2 hε hε' hwin hcount)

end
end FinalLayer
