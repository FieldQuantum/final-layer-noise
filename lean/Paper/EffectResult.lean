import Paper.EffectCost
import Paper.OracleInputSample

/-! # General local readout with fixed numerical effects and arbitrary gate replies -/
set_option autoImplicit false
namespace Paper.EffectSampler
open Real Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.Heterogeneous
open Paper.EffectPrecision Paper.CycleCircuit
open Paper.ReadoutSeeds (Seed Table)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (Label)
open Paper.OracleInput (bits gateBits rows)

open MeasureTheory
open Paper.CyclePrecision (Ensemble Raw Input Answers)
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.OracleInput (WidthConstant)
variable {σ : ℕ → Fin 4} {L d b w r K m A : ℕ} {H : Site L → Code}
  {M : Site L → QubitChannel} {U : Gates σ L d} {ε C c : ℝ}

open Paper.CycleColumns (PolynomialIn)
open Paper.CyclePrecision (Sufficient inverse_parameter)
variable {Z : ℝ} {a : Effects L} {α : ℕ → ℕ → ℕ}
noncomputable section

def Meets (σ : ℕ → Fin 4) (L d K A m : ℕ) (M : Site L → QubitChannel)
    (a : Effects L) (ε : ℝ) : Prop :=
  ∃ G : Ensemble σ L d → ℝ,
    Integrable G (productHaar (Index σ L d)) ∧
      (∫ S, G S ∂productHaar (Index σ L d)) ≤ ε ∧
      ∀ S z, Supplied (embed S) M A m z a → tv (target M S) (law A K m z a) ≤ G S

theorem Meets.mean {z : Ensemble σ L d → Raw σ L d}
    (h : Meets σ L d K A m M a ε) (hz : Measurable z)
    (hs : ∀ S, Supplied (embed S) M A m (z S) a) :
    Integrable (fun S => tv (target M S) (law A K m (z S) a)) (productHaar (Index σ L d)) ∧
    (∫ S, tv (target M S) (law A K m (z S) a) ∂productHaar (Index σ L d)) ≤ ε := by
  obtain ⟨G,hi,he,hu⟩ := h
  exact actual_mean hi he (law_measurable hz A K m a) (fun S => hu S _ (hs S))


theorem meets [Nonempty (Site L)]
    (hσ : Cyclic σ) (hd : 4 ≤ d) (h : GroupAssembly.Scale σ d C c)
    (hK : WidthConstant C c K) (hL : 1 ≤ L) (hε : 0 < ε) (hm : 1 ≤ ε*m)
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*common M) :
    Meets σ L d K A m M a ε := by
  by_cases hl : L = 1
  · subst L
    refine ⟨fun _ => ε,integrable_const _,by simp,fun _ _ hs => ?_⟩
    refine (singleton_tv hs K).trans ?_
    have hb := finite_budget 1 hε hm
    simp only [Nat.cast_one, one_mul] at hb
    linarith
  have hL' : 2 ≤ L := by omega
  obtain ⟨hi,he⟩ := envelope_mean h hK hL (common_bounds M) hε hm (hr.resolve_left hl)
    (shift hσ hL' hd (measurements A m a))
  exact ⟨_,hi,he,fun _ _ hs => program_tv hσ hL' hd hs K⟩

structure Simulation (σ : ℕ → Fin 4) (d K : ℕ) (Z : ℝ) : Prop where
  cyclic : Cyclic σ
  depth : 4 ≤ d
  width : 0 < K
  rate : 0 < Z
  precise : PolynomialIn (request d)
  charges : ∀ {α : ℕ → ℕ → ℕ}, PolynomialIn α →
    PolynomialIn (fun n m => budget d K (α n m) n m)
  cost : ∀ {L m A : ℕ}, 1 ≤ L → ∀ {U : Gates σ L d} {M : Site L → QubitChannel}
    {z : Raw σ L d} {a : Effects L}, Supplied U M A m z a → ∀ s : Tape L m,
      (program A K m z a s).2 ≤ budget d K A (L*L) m
  accurate : ∀ {L m A : ℕ} [Nonempty (Site L)] {M : Site L → QubitChannel}
    {ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 → 1 ≤ ε*m → Sufficient Z (L*L) (common M) ε →
      ∀ a, Meets σ L d K A m M a ε

theorem with_constants (hσ : Cyclic σ) (hd : 4 ≤ d) (h : GroupAssembly.Scale σ d C c)
    (hK : WidthConstant C c K) (hk : 0 < K) (hZ : 0 < Z)
    (hz : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) :
    Simulation σ d K Z := by
  refine ⟨hσ,hd,hk,hZ,requests d, fun hα => budget_polynomial d K hα,
    by intro L m A hL U M z a hs s; exact program_cost hσ hL hd hs K s, ?_⟩
  intro L m A _ M ε hL hε h1 hm hr a
  exact meets hσ hd h hK hL hε hm ((CyclePrecision.rate_of_sufficient hZ hL hε hr).imp_right
    (le_trans (hz ε hε h1)))

theorem of_scale (hσ : Cyclic σ) (hd : 4 ≤ d) (h : GroupAssembly.Scale σ d C c) :
    ∃ (K : ℕ) (Z : ℝ), Simulation σ d K Z := by
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant h.pos C
  obtain ⟨Z,hZ,hz⟩ := h.sampling_constant
  exact ⟨K,Z,with_constants hσ hd h hK hk hZ hz⟩

theorem Simulation.expected [Nonempty (Site L)] {z : Ensemble σ L d → Raw σ L d}
    (p : Simulation σ d K Z) (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 1 ≤ ε*m) (hr : Sufficient Z (L*L) (common M) ε)
    (hz : Measurable z) (hs : ∀ S, Supplied (embed S) M A m (z S) a) :
    (∀ S s, (program A K m (z S) a s).2 ≤ budget d K A (L*L) m) ∧
    Integrable (fun S => tv (target M S) (law A K m (z S) a)) (productHaar (Index σ L d)) ∧
    (∫ S, tv (target M S) (law A K m (z S) a) ∂productHaar (Index σ L d)) ≤ ε :=
  ⟨fun S => p.cost hL (hs S), (p.accurate hL he he' hm hr a).mean hz hs⟩

theorem standard_simulation :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ (K : ℕ) (Z : ℝ), Simulation standard d K Z := by
  obtain ⟨d₀,h₀,H⟩ := FullBand.scale
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  exact of_scale standard_cyclic (by omega) (OracleInput.standard_scale h)

end
end Paper.EffectSampler
