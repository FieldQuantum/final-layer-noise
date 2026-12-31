import Paper.Seeded.PhaseReady
import Paper.Seeded.SpecialReadout
import Paper.Seeded.BandBudget

/-!
# ArXiv Theorem 2 and readout corollary, finite precision

For the fixed four-matching cycle and independent Haar SU(4) gates, the
integrand is the actual TV error of the law with dyadic mask, local draws
and filling. The window retains physical row order. 'constant_count'
witnesses the threshold on a short window for every fixed tolerance.
See 'Paper.Seeded.SpecialRefined.refined' for Eq. (11a) before rounding.

These are accuracy statements. Gate inputs are encoded after the exact
basis rotation. The separate size and cut estimates in Paper.Seeded.BandBudget
do not assert a polynomial running time for the reference evaluator.
-/

set_option autoImplicit false
namespace Paper.Seeded.ArxivTwo

open Real Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.SpecialHaar
open Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow Paper.Seeded.GatePrecision

noncomputable section
variable {d L : ℕ} {K ε : ℝ}

/-- A single K, chosen independently of the readout channel. -/
theorem channel_at (hd : 2 ≤ d) (ha : PhaseReady.Ready d K)
    (N : QubitChannel) (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : K * log (2/ε) ≤ ↑(L*L) * gammaEff N) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    let μ := circuitSU (Fin (circuitEdges L d).length)
    Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨hg,hg',_⟩ := rate_bounds hl hlh hh
  exact SpecialReadout.output hd N hL _ he (ha L ε _ hL he he' hg hg' hr)

/-- Corollary 'cor:readout', homogeneous fixed single-qubit channel. -/
theorem channel :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      K * log (2/ε) ≤ ↑(L*L) * gammaEff N →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := PhaseReady.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  exact ⟨K,hK,fun _ N _ hL he he' hr => channel_at (by omega) ha N hL he he' hr⟩

/-- Theorem 2, error of the finite sampler on the final depolarizing channel. -/
theorem depolarizing :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1), K * log (2/ε) ≤ ↑(L*L) * γ →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let N := depolarizingChannel γ hg hg'
      Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := channel
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  exact ⟨K,hK,fun L ε γ hL he he' hg hg' hr =>
    ha L (depolarizingChannel γ hg hg') ε hL he he'
      (by rw [(table1_depolarizing hg hg').1]; exact hr)⟩

/-- With ε fixed, the sufficient ideal mean replacement count is attained
for all large enough L, on the short branch. The implemented mask has a
weakly smaller mean because the erasure probability is rounded down. -/
theorem constant_count :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n : ℝ := ↑(L*L)
      let γ := K * log (2/ε) / n
      let w := ⌈K * log (2*n/ε)⌉₊
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      2 ≤ L ∧ 0 < γ ∧ n * γ = K * log (2/ε) ∧ 1 ≤ w ∧ w ≤ L/4 ∧
      (∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)) = K * log (2/ε) ∧
      (∑ S : Finset (Site L), maskWeight (down b γ) S * (S.card : ℝ)) ≤ K * log (2/ε) ∧
      ∃ h0 : 0 ≤ γ, ∃ h1 : γ ≤ 1,
        let N := depolarizingChannel γ h0 h1
        Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := PhaseReady.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨K,hK,ha⟩ := h d hd
  have hid : BandReadout.Ready d K := by
    intro L ε γ hL he he' hg hg' hr
    exact ha L ε γ hL he he' hg hg' hr id measurable_id
      (fun _ _ => ⟨1,norm_one, (one_smul _ _).symm⟩)
  refine ⟨K,hK,?_⟩
  intro ε he he'
  obtain ⟨L₀,ht⟩ := BandReadout.constant_expected_count hd2 hK hid he he'
  refine ⟨L₀,?_⟩
  intro L hL n γ w b μ
  obtain ⟨h2,hg,hμ,hw,hs,hm,hm',h0,h1,_⟩ := ht L hL
  refine ⟨h2,hg,hμ,hw,hs,hm,hm',h0,h1,?_⟩
  have hh := channel_at hd2 ha (depolarizingChannel γ h0 h1) h2 he he'
    (by rw [(table1_depolarizing h0 h1).1]; exact hμ.ge)
  dsimp only at hh
  rw [window, if_pos hs] at hh
  exact hh

end
end Paper.Seeded.ArxivTwo
