import Paper.SpecialUnitary
import Paper.Readout

/-! Error guarantees for the SU(4) ensemble in the manuscript. The projection to
Born probabilities precedes the transfer. Rounded entries depend on the chosen
phase, so the rounded errors are compared pointwise to exact prediction costs. -/
set_option autoImplicit false
namespace Paper.SpecialUnitary
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.MainTheorems Paper.ChannelsConcrete
open Paper.AdaptiveWindow Paper.FinitePrecision Paper.IntegerQuery Paper.Consequences
noncomputable section

abbrev CircuitIndex (L d : ℕ) := Fin (circuitEdges L d).length
abbrev SpecialGates (L d : ℕ) := CircuitIndex L d → SU4

variable {L d : ℕ}

def retainedTV (L d w : ℕ) (γ : ℝ) (U : Gates L d) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    tv (marginalDist (circuitBorn L d U) (univ \ S))
      (rowSampler (circuitBorn L d U) (univ \ S) w)

/-- Ideal arithmetic, including arbitrary fixed output rotations before the test. -/
theorem retained_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
        ∀ W : Gates L d,
        let μ := productHaar (CircuitIndex L d)
        let f := fun S => retainedTV L d w γ (W * embed S)
        let n : ℝ := ↑(L * L)
        Integrable f μ ∧ (∫ S, f S ∂μ) ≤ C * n^3 * (exp (-c * w) + exp (-c * (n * γ))) := by
  obtain ⟨d₀,h16,h⟩ := concrete_theorem1_retained
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨C,c,_,hC,hc,_,hb⟩ := h d hd
  refine ⟨C,c,hC,hc,?_⟩
  intro L w γ hL hw hγ hγ' W μ f n
  have hi : Integrable (retainedTV L d w γ) (circuitHaar (CircuitIndex L d)) :=
    integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _
  have hp (V U : Gates L d) (e : SamePhase V U) :
      retainedTV L d w γ V = retainedTV L d w γ U := by
    unfold retainedTV
    rw [born_eq e]
  obtain ⟨hi',he⟩ := transfer hi hp W
  exact ⟨hi', he.le.trans (hb L w γ hL hw hγ hγ').2.1⟩

/-- The exact loss-averaged prediction cost is invariant under each gate phase. -/
theorem prediction_transfer (w : ℕ) (γ : ℝ) (W : Gates L d) :
    let μ := productHaar (CircuitIndex L d)
    let f := fun S => prediction L d w γ (W * embed S)
    Integrable f μ ∧ (∫ S, f S ∂μ) =
      ∫ U, prediction L d w γ U ∂circuitHaar (CircuitIndex L d) := by
  apply transfer (prediction_integrable L d w γ) _ W
  intro V U e
  unfold prediction
  rw [born_eq e]

theorem mask_integrable (L d w b : ℕ) (S : Finset (Site L)) (W : Gates L d) :
    Integrable (fun A => maskTV L d w b S (W * embed A)) (productHaar (CircuitIndex L d)) := by
  let T := univ \ S
  have hm : Measurable (maskTV L d w b S) := by
    unfold maskTV tv
    refine (Finset.measurable_sum _ fun z _ => ?_).div measurable_const
    have hp : Measurable fun U => marginalDist (circuitBorn L d U) T z :=
      Finset.measurable_sum _ fun _ _ => (continuous_circuitBorn L d _).measurable
    simp only [seedLaw_eq]
    exact continuous_abs.measurable.comp
      (hp.sub (Paper.GatePrecision.measurable_rule T w (L*L+b) b z))
  refine Integrable.mono' (integrable_const 1)
    (hm.comp (measurable_embed.const_mul W)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun A => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ maskTV L d w b S (W * embed A) from
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
  unfold maskTV
  rw [seedLaw_eq]
  exact tv_le_one_of_prob (sampler_marginalDist_nonneg (circuitBorn_nonneg _ _ _) T)
    (sampler_marginalDist_sum_one (circuitBorn_sum _ _ _) T)
    (WindowRule.law_nonneg _ _ _) (WindowRule.law_sum_one _ _ _)

def Guarantee (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L * L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    let z := K * log (↑(L * L) / ε)
    z ≤ ↑(L * L) * γ → ∀ W : Gates L d,
    let f := fun A => ∑ S, maskWeight γ S *
      maskTV L d (window L z) (coinBits (L * L) ε) S (W * embed A)
    let μ := productHaar (CircuitIndex L d)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε

/-- The unrounded prediction bound is the only quantity transferred across groups. -/
theorem finite_retained :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ Guarantee d K := by
  obtain ⟨d₀,h16,h⟩ := adaptive_prediction
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,hp⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L ε γ hn hε hε' hγ hγ' z hz W f μ
  let w := window L z
  let b := coinBits (L*L) ε
  let g := fun A => prediction L d w γ (W * embed A)
  have hi : Integrable f μ := integrable_finset_sum _ fun S _ =>
    (mask_integrable L d w b S W).const_mul _
  obtain ⟨hg,he⟩ := prediction_transfer w γ W
  have hb : (∫ A, g A ∂μ) ≤ ε / 2 :=
    he.le.trans (hp L ε γ hn hε hε' hγ hγ' hz)
  have hle (A) : f A ≤ g A + ε / 2 := by
    simp only [f, maskTV, seedLaw_eq]
    exact roundedTV_le (by omega) w hε hγ hγ' (W * embed A)
  refine ⟨hi,(integral_mono hi (hg.add (integrable_const _)) hle).trans ?_⟩
  change (∫ A, g A + ε / 2 ∂μ) ≤ ε
  rw [integral_add (show Integrable g μ from hg) (integrable_const _)]
  simpa [μ] using (show (∫ A, g A ∂μ) + ε / 2 ≤ ε by linarith)

/-- Pointwise readout contraction with the actual, rounded input gates. -/
theorem pointwise_channel (hd : 2 ≤ d) (hL : 2 ≤ L) (N : QubitChannel)
    (w b : ℕ) (U : Gates L d) :
    Readout.error L d N w b U ≤
      (∑ S, maskWeight (gammaEff N) S * maskTV L d w b S (rotated N U)) +
        ↑(L*L) * (1 / 2 ^ b + 1 / 2 ^ b) := by
  obtain ⟨hl, hlh, hh⟩ := lam_bounds N
  obtain ⟨hγ, hγ', hq, hq', _⟩ := rate_bounds hl hlh hh
  apply (tv_triangle _ (dyadicChannel N w b U) _).trans
  refine add_le_add ?_ (Readout.readout_rounding N w b U)
  rw [dyadic_channel_eq hd N hL]
  simp only [maskTV, seedLaw_eq]
  exact filledTV_le w b hγ hγ' hq hq' (rotated N U)

/-- Includes the two rounded readout rates and unitary basis absorption.
The budget leaves ε/4 unused. -/
theorem finite_channel {K : ℝ} (hd : 2 ≤ d) (h : Guarantee d K)
    (N : QubitChannel) (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : K * log (↑(L*L) / (ε/2)) ≤ ↑(L*L) * gammaEff N) :
    let w := window L (K * log (↑(L*L) / (ε/2)))
    let b := coinBits (L*L) (ε/2)
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => Readout.error L d N w b (embed A)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 3 * ε / 4 := by
  intro w b μ f
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨hγ,hγ',_⟩ := rate_bounds hl hlh hh
  let W := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun _ => eigenUnitary N)
  let g := fun A => ∑ S, maskWeight (gammaEff N) S * maskTV L d w b S (W * embed A)
  have hg : Integrable g μ ∧ (∫ A, g A ∂μ) ≤ ε / 2 :=
    h L (ε / 2) _ (by nlinarith) (half_pos hε) (by linarith) hγ hγ' hr W
  have he (A) : f A ≤ g A + ε / 4 := by
    have hx : rotated N (embed A) = W * embed A := by
      rw [Paper.FinitePrecision.rotated, dif_pos ⟨hL, hd⟩]
      rfl
    apply (pointwise_channel hd hL N w b (embed A)).trans
    rw [hx]
    exact add_le_add le_rfl ((Readout.readout_budget
      (show 0 < L * L by nlinarith) (half_pos hε)).trans (by linarith))
  have hI : Integrable (fun A => g A + ε / 4) μ := hg.1.add (integrable_const _)
  have hJ : Integrable f μ := by
    apply hI.mono' ((Readout.measurable_error N w b).comp measurable_embed).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun A => ?_
    change ‖f A‖ ≤ g A + ε / 4
    rw [Real.norm_of_nonneg (show 0 ≤ f A from
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
    exact he A
  refine ⟨hJ,(integral_mono hJ hI he).trans ?_⟩
  rw [integral_add hg.1 (integrable_const _)]
  have hc : (∫ _ : SpecialGates L d, ε / 4 ∂μ) = ε / 4 := by simp [μ]
  rw [hc]
  linarith [hg.2]

end
end Paper.SpecialUnitary
