import Paper.NewBounds
import Paper.NewChannelLimit
import Paper.NewFixedConfidence
import Paper.NewObservablePhysical
import Paper.NewSampler
import Paper.NewBranch
import Paper.UniformAccuracy

/-! # Simultaneous statements for the arXiv manuscript -/
set_option autoImplicit false
namespace Paper.ArxivResults
open Real Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
noncomputable section

structure Results (d : ℕ) (C c : ℝ) (W : ℕ) (Z : ℝ) : Prop where
  width : WidthConstant C c W
  log_budget : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)
  bounds : ∀ {σ : ℕ → Fin 4}, Cyclic σ → NewBounds.Bounds σ d C c
  binary : Article.BinaryGuarantee d W Z
  rates : ∀ T j : ℕ, ∃ B q : ℕ, NewSampler.Rates d W T j B q Z
  finite : ∀ T j : ℕ, ∃ P : ℝ, 0 < P ∧ ∃ p : ℕ,
    NewBranch.FiniteRun d W Z T j P p ∧ NewBranch.FiniteRun d W Z 16 1 P p
  uniform_log : ∃ (A k : ℕ) (R : ℝ), 0 < k ∧ 0 < R ∧
    ∀ T j : ℕ, UniformAccuracy.Guarantee d W A k T j R ∧
      ∃ B q D r : ℕ, UniformAccuracy.Time d W A k T j B q D r
  mean_loss : Article.ConstantExperiment d W Z
  fixed : NewFixed.Sampling d W Z
  confidence : ∀ a b : ℝ, 0 < a → 0 < b → NewFixed.Confidence d W Z a b
  readout : NewChannel.Guarantees d C c W Z
  product : NewObservable.Physical d W Z
  estimate : NewObservable.Estimating d W Z

/-- Choose all constants before the accuracy, the lattice, and the service. -/
theorem complete {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (W : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < W ∧ 0 < Z ∧
      Results d C c W Z := by
  obtain ⟨C,c,hC,hc,H⟩ := NewDepth.uniform_scale hd
  obtain ⟨W,hW,hw⟩ := width_constant hc C
  obtain ⟨Y,hY,hy⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hy
  let Z := 3*Y
  have hZ : 0 < Z := by unfold Z; positivity
  have hz (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) : log (4*C/ε)/c ≤ Z * log (2/ε) :=
    (hy ε he he').trans (mul_le_mul_of_nonneg_right
      (by unfold Z; linarith) (log_nonneg ((le_div_iff₀ he).mpr (by linarith))))
  have dep : ∀ {σ : ℕ → Fin 4}, Cyclic σ → Simulation σ d W Z :=
    fun {_} hσ => simulation_with_constants (H hσ) hw hW hZ hz
  have eff : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d W Z :=
    fun {_} hσ => EffectSampler.with_constants hσ (by omega) (H hσ) hw hW hZ hz
  have base : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d W Y :=
    fun {_} hσ => EffectSampler.with_constants hσ (by omega) (H hσ) hw hW hY hy
  have hm : NewFixed.Mean d W Z :=
    NewFixed.Mean.mono (D := 2*Y) (NewFixed.mean_of_scale hw hY hy H) (by unfold Z; linarith)
  have hb := Article.binary_of_simulation dep
  obtain ⟨A,k,R,hk,hR,hu⟩ := UniformAccuracy.of_scale H hw hW hZ dep
  exact ⟨C,c,W,Z,hC,hc,hW,hZ,hw,hz,fun {_} hσ => NewBounds.of_scale (H hσ),
    hb,NewSampler.of_binary hZ hb,NewBranch.monomial_of_binary hZ hb,
    ⟨A,k,R,hk,hR,fun T j => ⟨hu T j,UniformAccuracy.run_time d W A k T j⟩⟩,
    Article.constant_of_oracle (fun {_} hσ => (dep hσ).service) hZ,
    NewFixed.sampling_of_mean hm,
    fun _ _ ha hb' => NewFixed.confidence_of_mean hZ hm ha hb',
    NewChannel.of_scale (by omega) hC hw hZ hz H,
    NewObservable.physical_of_sampling (NewObservable.sampling_of_simulations hd eff),
    (NewObservable.of_simulations hd base).2⟩

end
end Paper.ArxivResults
