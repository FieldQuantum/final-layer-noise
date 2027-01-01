import Paper.BandChain
import Paper.BandLift
import Paper.WholeCost

/-!
# Sampling retained outcomes with a constant mean loss at fixed precision

S1, S5 and S6 in the SU(4) product ensemble. The depth threshold in this
module is existential. It comes from the row and column two-point estimates.
-/
set_option autoImplicit false
namespace Paper.FullBand
open Finset Real MeasureTheory
open FinalLayer hiding side
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.MainTheorems Paper.FinitePrecision
open Paper.AdaptiveWindow Paper.Consequences Paper.FixedCount Paper.SpecialUnitary
open Paper.ChannelsConcrete Paper.BandClosure Paper.BandConsequences Paper.RoundingBridge
open Paper.BandGeometry Paper.BandLift Paper.SharpModel
noncomputable section

/-- All four fields of the S4 estimate are realized on the same circuit. -/
theorem physical :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ P : Parameters, Physical P d := by
  obtain ⟨ds, hs, S⟩ := sliding
  obtain ⟨db, hb, B⟩ := WholeCost.deleted
  refine ⟨max ds db, hs.trans (le_max_left _ _), ?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by omega
  have hD : (0:ℝ) < side d := by exact_mod_cast (show 0 < side d from side_pos hd1)
  obtain ⟨b,hb',hcost⟩ := B d (by omega)
  exact physical_at (by omega : 2 ≤ d) (by positivity) hb' (by positivity)
    (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))
    (fun _ w _ hN hg hg' => BandChain.decomposition hd1 hN w hg hg')
    (S d (by omega)) hcost

theorem scale :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, Scale d C c := by
  obtain ⟨d₀,h16,H⟩ := physical
  refine ⟨d₀,h16,?_⟩
  intro d hd
  obtain ⟨P,hp⟩ := H d hd
  exact scale_of_physical hp

/-- S1 for retained outcomes, allowing an arbitrary fixed gate translation. -/
theorem retained :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
        ∀ W : Gates L d,
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => retainedTV L d w γ (W * embed A)
        let n : ℝ := ↑(L*L)
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨d₀,h16,H⟩ := scale
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  refine ⟨C,c,h.large,h.pos,?_⟩
  intro L w γ hL hw hg hg' W
  obtain ⟨hi,he⟩ := shifted_transfer L d w γ W
  exact ⟨hi,he.le.trans (h.short L w γ hL hw hg hg')⟩

/-- The same ideal-arithmetic estimate after independent fair replacement. -/
theorem depolarized :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn (depolarizingChannel γ hg hg')
          (circuitState L d (embed A))) (fair L d w γ (embed A))
        let n : ℝ := ↑(L*L)
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨d₀,h16,H⟩ := scale
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  refine ⟨C,c,h.large,h.pos,?_⟩
  intro L w γ hL hw hg hg'
  obtain ⟨hi,he⟩ := fair_tv L d w hg hg'
  exact ⟨hi,he.trans (h.short L w γ hL hw hg hg')⟩

/-- S5 for the full finite-seed law, including the measurement rotation. -/
theorem channel :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
        let n : ℝ := ↑(L*L)
        let w := window L (log (4*C*n/ε)/c)
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (ReadoutSeeds.law N w b (embed A))
        log (4*C/ε)/c ≤ n * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := physical
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨P,hp⟩ := H d hd
  exact BandConsequences.channel (by omega : 2 ≤ d) hp

open Paper.LossCount

/-- S6 for the rounded sweep with a prescribed number of missing outcomes. -/
theorem fixed_count :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 1 ≤ L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        K * log (2 / ε) ≤ k →
        let n := L * L
        let δ := ε / factor n k
        let w := window L (log (4*C*n/δ) / c)
        let μ := productHaar (CircuitIndex L d)
        let f := fun S A => maskTV L d w (coinBits n δ) S (embed A)
        (∀ S, Integrable (f S) μ) ∧ uniformMean k (fun S => ∫ A, f S A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := physical
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨P,hp⟩ := H d hd
  exact BandConsequences.fixed hp

/-- Accuracy of the rounded retained sampler, including the full-history fallback. -/
theorem implemented :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε →
        log (4*C/ε)/c ≤ ↑(L*L) * γ →
        let n := L*L
        let w := window L (log (4*C*n/ε)/c)
        let b := coinBits n ε
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => ∑ S, maskWeight γ S * maskTV L d w b S (embed A)
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := scale
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  refine ⟨C,c,h.large,h.pos,?_⟩
  intro L γ ε hL hg hg' he hz
  simpa only [one_mul] using h.finite hL hg hg' he hz 1

end
end Paper.FullBand
