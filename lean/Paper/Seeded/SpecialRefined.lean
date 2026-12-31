import Paper.Seeded.TheoremTwo
import Paper.Seeded.SpecialHaar
import Paper.Seeded.PhaseCircuit

/-!
# ArXiv Methods Eq. (11a) with independent SU(4) gates

The retained error is a mask average of total variation distances. The
filled error takes TV *after* mixing over masks. Both are computed for each
circuit before taking its Haar expectation. These are the ideal laws,
before any encoding or rounding. The proof keeps the constants from the
U(4) bound because the ideal laws are invariant under independent phases.
-/

set_option autoImplicit false
namespace Paper.Seeded.SpecialRefined

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.HaarMeasure Paper.Seeded.SpecialHaar
open Paper.Seeded.MainTheorems Paper.Seeded.ChannelsConcrete Paper.Seeded.PhaseCircuit

noncomputable section

/-- Integrability and the value of the expectation transfer together.
Pointwise phase invariance is required of the actual observable. -/
private theorem invariant_transfer {ι : Type} [Fintype ι] (F : (ι → Gate EdgeSpace) → ℝ)
    (hm : Measurable F) (hi : Integrable F (circuitHaar ι))
    (hp : ∀ U V, SamePhase U V → F V = F U) :
    Integrable F (circuitSU ι) ∧ (∫ U, F U ∂circuitSU ι) = ∫ U, F U ∂circuitHaar ι := by
  have he (U : ι → Gate EdgeSpace) : F (fun j => project (U j)) = F U :=
    hp U _ (fun j => project_phase (U j))
  constructor
  · apply ((circuit_preserving ι).integrable_comp hm.aestronglyMeasurable).mp
    simpa only [Function.comp_def, he] using hi
  · rw [transfer F hm]
    simp_rw [he]

private lemma measurable_tv {X Z : Type} [MeasurableSpace X] [Fintype Z]
    {p q : X → Z → ℝ} (hp : ∀ z, Measurable fun U => p U z)
    (hq : ∀ z, Measurable fun U => q U z) :
    Measurable fun U => tv (p U) (q U) :=
  (Finset.measurable_sum _ fun z _ =>
    continuous_abs.measurable.comp ((hp z).sub (hq z))).div measurable_const

variable (L d w : ℕ) (γ : ℝ)

/-- Error on retained sites, averaged over the classical mask. -/
def retainedTV (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    tv (marginalDist (circuitBorn L d U) (univ \ S))
       (rowSampler (circuitBorn L d U) (univ \ S) w)

/-- Output error after mixing the masks and inserting fair bits. -/
def filledTV (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : ℝ :=
  tv (push (fun S : Finset (Site L) => maskWeight γ S)
       (fun S => push (marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
     (push (fun S : Finset (Site L) => maskWeight γ S)
       (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))

private lemma marginal_measurable (T : Finset (Site L)) (z : ↥T → Bool) :
    Measurable fun U => marginalDist (circuitBorn L d U) T z :=
  Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable

theorem retained_transfer :
    Integrable (retainedTV L d w γ) (circuitSU (Fin (circuitEdges L d).length)) ∧
    (∫ U, retainedTV L d w γ U ∂circuitSU (Fin (circuitEdges L d).length)) =
      ∫ U, retainedTV L d w γ U ∂circuitHaar (Fin (circuitEdges L d).length) := by
  apply invariant_transfer
  · unfold retainedTV
    exact Finset.measurable_sum _ fun S _ => measurable_const.mul
      (measurable_tv (marginal_measurable L d (univ \ S)) (measurable_rowSampler (univ \ S) w))
  · exact integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _
  · intro U V h
    rw [retainedTV, retainedTV, born_eq h]

theorem filled_transfer (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Integrable (filledTV L d w γ) (circuitSU (Fin (circuitEdges L d).length)) ∧
    (∫ U, filledTV L d w γ U ∂circuitSU (Fin (circuitEdges L d).length)) =
      ∫ U, filledTV L d w γ U ∂circuitHaar (Fin (circuitEdges L d).length) := by
  apply invariant_transfer
  · unfold filledTV push
    apply measurable_tv
    · exact fun _ => Finset.measurable_sum _ fun S _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ => (marginal_measurable L d (univ \ S) z).mul measurable_const)
    · exact fun _ => Finset.measurable_sum _ fun S _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ => (measurable_rowSampler (univ \ S) w z).mul measurable_const)
  · exact integrable_tv_depol_out w hg hg'
  · intro U V h
    rw [filledTV, filledTV, born_eq h]

/-- The first comparison in Eq. (11a), with no size or width restriction. -/
theorem filled_le_retained (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (∫ U, filledTV L d w γ U ∂circuitSU (Fin (circuitEdges L d).length)) ≤
    ∫ U, retainedTV L d w γ U ∂circuitSU (Fin (circuitEdges L d).length) :=
  integral_mono (filled_transfer L d w γ hg hg').1 (retained_transfer L d w γ).1
    (fun U => depol_tv_le_retained w hg hg' U)

/-- ArXiv Eq. (11a), retained sites. The constants are selected at each
depth before the size, window and noise parameters. -/
theorem refined :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      (∫ U, (∑ S : Finset (Site L), maskWeight γ S *
        tv (marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
        ∂circuitSU (Fin (circuitEdges L d).length)) ≤
        C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) := by
  obtain ⟨d₀,h₀,h⟩ := TheoremTwo.bounds
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,hb,_⟩ := h d hd
  refine ⟨c,C,hc,hC,?_⟩
  intro L w γ hL hw hg hg'
  exact (retained_transfer L d w γ).2.le.trans (hb L w γ hL hw hg hg')

/-! ## Exact readout in an arbitrary fixed measurement basis -/

private lemma channel_phase (N : QubitChannel)
    {U V : Fin (circuitEdges L d).length → Gate EdgeSpace} (h : SamePhase U V) :
    channelSamplerLaw N w V = channelSamplerLaw N w U := by
  obtain ⟨z,hz,he⟩ := state_eq h
  let W := fun _ : Site L => eigenUnitary N
  have hrot : applyAllSingles W (circuitState L d V) =
      z • applyAllSingles W (circuitState L d U) := by
    funext x
    simp only [he, applyAllSingles_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hp : bornProb (applyAllSingles W (circuitState L d V)) =
      bornProb (applyAllSingles W (circuitState L d U)) := by
    funext x
    simp only [hrot, bornProb, Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
  unfold channelSamplerLaw
  rw [hp]

theorem channel_transfer (N : QubitChannel) :
    Integrable (fun U => tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U))
      (circuitSU (Fin (circuitEdges L d).length)) ∧
    (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
      ∂circuitSU (Fin (circuitEdges L d).length)) =
    ∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
      ∂circuitHaar (Fin (circuitEdges L d).length) := by
  apply invariant_transfer
  · apply measurable_tv
    · intro x
      unfold noisyBorn
      exact Complex.continuous_re.measurable.comp
        (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
          ((Complex.continuous_conj.measurable.comp (continuous_circuitState L d a).measurable).mul
            measurable_const).mul (continuous_circuitState L d b).measurable)
    · intro x
      unfold channelSamplerLaw push
      exact Finset.measurable_sum _ fun S _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ =>
          (measurable_rowSampler_rotated (eigenUnitary N) (univ \ S) w z).mul measurable_const)
  · exact integrable_tv_channel N w
  · intro U V h
    rw [noisyBorn_eq N h, channel_phase L d w N h]

/-- The same ideal bound applies to every homogeneous final qubit channel.
The constants do not depend on the channel. -/
theorem refined_channel_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (N : QubitChannel), 2 ≤ L → w ≤ L/4 →
      (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
        ∂circuitSU (Fin (circuitEdges L d).length)) ≤
        C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*gammaEff N))) := by
  obtain ⟨d₀,h₀,h⟩ := TheoremTwo.bounds
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,hb,_⟩ := h d hd
  refine ⟨c,C,hc,hC,?_⟩
  intro L w N hL hw
  exact (channel_transfer L d w N).2.le.trans
    (BandAccuracy.refined_channel_bound (by omega) hb N hL hw)

end
end Paper.Seeded.SpecialRefined
