import Paper.ArticleComplete
import Paper.ReviewIterateRate
import Paper.NewDepth

/-!
# arXiv S1. Joint error estimates for retained and completed strings

The retained cost averages TV over the Bernoulli mask inside the gate
integral. The second cost compares the two completed distributions after
mixing over masks, still at a fixed circuit. Both estimates use the same
constants before the choice of schedule, side, window or loss rate.
-/

set_option autoImplicit false
namespace Paper.NewBounds
open Real MeasureTheory FinalLayer Finset Paper.Sampler
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.GroupAssembly
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w : ℕ} {C c γ : ℝ}

/-- Bernoulli averaging commutes with the SU(4) gate integral.
Each fixed-mask error is integrable even at masks of zero probability. -/
theorem mask_integral (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) :
    let μ := productHaar (Index σ L d)
    let e := fun (S : Finset (Site L)) A =>
      tv (marginalDist (born σ L d (embed A)) (univ \ S))
        (rowSampler (born σ L d (embed A)) (univ \ S) w)
    (∀ S, Integrable (e S) μ) ∧
    (∫ A, retainedTV σ L d w γ (embed A) ∂μ) =
      ∑ S : Finset (Site L), maskWeight γ S * ∫ A, e S A ∂μ := by
  intro μ e
  have he (S : Finset (Site L)) : Integrable (e S) μ := by
    simpa only [e, μ, one_mul] using
      (born_transfer (σ := σ) (L := L) (d := d)
        (fun p => tv (marginalDist p (univ \ S)) (rowSampler p (univ \ S) w))
        (integrable_tv_retained (univ \ S) w) 1).1
  refine ⟨he, ?_⟩
  change (∫ A, ∑ S, maskWeight γ S * e S A ∂μ) = _
  rw [integral_finset_sum _ fun S _ => (he S).const_mul (maskWeight γ S)]
  exact sum_congr rfl fun S _ => integral_const_mul _ _

/-- Fair independent completion and forgetting the mask are contractions
for each individual circuit. No averaging over Haar draws is used here. -/
theorem completion (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (U : Gates σ L d) :
    tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d U))
      (fillLaw w γ (1/2) (born σ L d U)) ≤ retainedTV σ L d w γ U := by
  simpa only [SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture,
    born, fillTV, fillTarget] using
    (fillTV_le (w := w) hγ hγ' (q := 1/2) (by norm_num) (by norm_num) U)

/-- S1 includes windows of width one through one quarter of the side.
The conclusion also covers the zero-width window and the singleton grid. -/
def Bounds (σ : ℕ → Fin 4) (d : ℕ) (C c : ℝ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
    let μ := productHaar (Index σ L d)
    let f := fun A => retainedTV σ L d w γ (embed A)
    let g := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed A))) (fillLaw w γ (1/2) (born σ L d (embed A)))
    let n : ℝ := ↑(L*L)
    let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
    let basic := C * n^3 * (exp (-c*w) + exp (-c*(n*γ)))
    Integrable f μ ∧ Integrable g μ ∧
    (∀ A, g A ≤ f A) ∧ (∫ A, g A ∂μ) ≤ (∫ A, f A ∂μ) ∧
    (∫ A, f A ∂μ) ≤ sharp ∧ (∫ A, g A ∂μ) ≤ sharp ∧
    (∫ A, f A ∂μ) ≤ basic ∧ (∫ A, g A ∂μ) ≤ basic

theorem of_average (hC : 0 ≤ C) (h : Article.AverageBounds σ d C c) :
    Bounds σ d C c := by
  intro L w γ hL hw hγ hγ' μ f g n sharp basic
  obtain ⟨hi,hf,hj,hg⟩ := h L w γ hL hw hγ hγ'
  have hn : 1 ≤ n := by
    change (1:ℝ) ≤ ↑(L*L)
    exact_mod_cast (show 1 ≤ L*L from Nat.mul_pos hL hL)
  have hsb : sharp ≤ basic := ReviewIterate.Rate.cubic hC hn
  have hgf : ∀ A, g A ≤ f A := fun A => completion hγ hγ' (embed A)
  exact ⟨hi,hj,hgf,integral_mono hj hi hgf,hf,hg,hf.trans hsb,hg.trans hsb⟩

theorem of_scale (h : Scale σ d C c) : Bounds σ d C c :=
  of_average (zero_le_one.trans h.large) (Article.average_of_scale h)

/-- Both error bounds at sufficient depth 550 in units of matching layers. -/
theorem joint (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Bounds σ d C c := by
  obtain ⟨C,c,hC,hc,H⟩ := NewDepth.uniform_scale hd
  exact ⟨C,c,hC,hc,fun {_} hσ => of_scale (H hσ)⟩

/-- One choice of depth constants also witnesses the binary-input sampler
and the fixed-accuracy experiment. Here K is the width coefficient, and
Z is the coefficient of the uniform log (2/ε) loss threshold. -/
theorem shared (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧
      OracleInput.WidthConstant C c K ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) ∧
      Article.ConstantExperiment d K Z ∧ Article.BinaryGuarantee d K Z ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Bounds σ d C c := by
  obtain ⟨C,c,hC,hc,H⟩ := NewDepth.uniform_scale hd
  obtain ⟨K,hK,hw⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  have h : ∀ {σ : ℕ → Fin 4}, Cyclic σ → CyclePrecision.Simulation σ d K Z :=
    fun {_} hσ => CyclePrecision.simulation_with_constants (H hσ) hw hK hZ hz
  exact ⟨C,c,K,Z,hC,hc,hK,hZ,hw,hz,
    Article.constant_of_oracle (fun {_} hσ => (h hσ).service) hZ,
    Article.binary_of_simulation h, fun {_} hσ => of_scale (H hσ)⟩

end
end Paper.NewBounds
