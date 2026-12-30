import Paper.ArticleBinaryAccuracy
import Paper.ArticleServices
import Paper.ArticleLoss
import Paper.CyclePrecisionFixedThreshold
import Paper.GroupAssemblyOutput

/-!
# Joint statement for the theorem and its three corollaries

One choice of constants works for all four statements. The exact
distributions are from the same circuit. The fixed-mask experiment has
its own loss coefficient Y. The charged trace programs spend three times
the sampling precision. All estimates are over independent SU(4) draws.
-/
set_option autoImplicit false
namespace Paper.Article
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.GroupAssembly
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (OracleGuarantee FixedGuarantee ConfidenceGuarantee)
open Paper.Sampler
noncomputable section

def AverageBounds (σ : ℕ → Fin 4) (d : ℕ) (C c : ℝ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
    let μ := productHaar (Index σ L d)
    let f := fun A => retainedTV σ L d w γ (embed A)
    let g := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed A))) (fillLaw w γ (1/2) (born σ L d (embed A)))
    let n : ℝ := ↑(L*L)
    let B := C * (n * exp (-c*w) + exp (-c*(n*γ)))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ B ∧ Integrable g μ ∧ (∫ A, g A ∂μ) ≤ B

theorem average_of_scale {σ : ℕ → Fin 4} {d : ℕ} {C c : ℝ}
    (s : Scale σ d C c) : AverageBounds σ d C c := by
  intro L w γ hL hw hγ hγ'
  obtain ⟨hi,hr⟩ := s.retained_ideal L w γ hL hw hγ hγ'
  obtain ⟨hj,hf⟩ := fair_tv σ L d w hγ hγ'
  exact ⟨hi,hr,hj,hf.trans (s.short L w γ hL hw hγ hγ')⟩

theorem complete {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z Y : ℝ),
    1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧ 0 < Y ∧
    OracleInput.WidthConstant C c K ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) ∧
    ConstantExperiment d K Z ∧ BinaryGuarantee d K Z ∧
    TraceProgram d K (3*Z) ∧ ProductProgram d K (3*Z) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      AverageBounds σ d C c ∧
      OracleGuarantee σ d K Z ∧ EffectSampler.OracleGuarantee σ d K Z ∧
      FixedGuarantee σ d K Y ∧
      ∀ a b : ℝ, 0 < a → 0 < b → ConfidenceGuarantee σ d K (Y*(a+b+1)) a b := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hK,hW⟩ := OracleInput.width_constant hc C
  obtain ⟨Y,hY,hy⟩ := LossCount.absorb_factor hc hC
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  have dep : ∀ {σ : ℕ → Fin 4}, Cyclic σ → CyclePrecision.Simulation σ d K Z :=
    fun {_} hσ => CyclePrecision.simulation_with_constants (H hσ) hW hK hZ hz
  have eff : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d K Z :=
    fun {_} hσ => EffectSampler.with_constants hσ (by omega) (H hσ) hW hK hZ hz
  obtain ⟨tr,pr⟩ := programs_of_simulations hd eff
  refine ⟨C,c,K,Z,Y,hC,hc,hK,hZ,hY,hW,hz,?_,binary_of_simulation dep,tr,pr,?_⟩
  · exact constant_of_oracle (fun {_} hσ => (dep hσ).service) hZ
  · intro σ hσ
    exact ⟨average_of_scale (H hσ),(dep hσ).service,(eff hσ).service,
      CyclePrecision.fixed_of_scale (H hσ) hW hy,
      fun _ _ ha hb => CyclePrecision.high_of_scale (H hσ) hW hy hY ha hb⟩

end
end Paper.Article
