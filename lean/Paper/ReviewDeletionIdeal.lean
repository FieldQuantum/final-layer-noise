import Paper.LiteralScale
import Paper.ArticleServices

/-!
# Ideal product-basis error for the cyclic Haar ensemble

The exact row histories use all sites surviving the common mask.
The additional replacements occur only after those histories.
-/
set_option autoImplicit false
namespace Paper.Heterogeneous
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.Sampler
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.CyclePrecision (Ensemble)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (common common_le common_bounds)
open Paper.OracleInput (rows)
noncomputable section
variable {σ : ℕ → Fin 4} {L d : ℕ}

theorem cyclic_ideal [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (M : Site L → QubitChannel) (w : ℕ) :
    let E := fun S : Ensemble σ L d => tv (EffectSampler.target M S)
      (rowLaw M (common M) w (state σ L d (embed S)))
    Integrable E (productHaar (Index σ L d)) ∧
    (∫ S, E S ∂productHaar (Index σ L d)) ≤ retainedError σ L d w (common M) := by
  intro E
  let W := fun i => eigenUnitary (M i)
  let A := absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) W
  let P := fun S : Ensemble σ L d => born σ L d (A * embed S)
  let Q := fun S : Ensemble σ L d => maskedLaw (common M)
    (fun i => gammaEff (M i)) (fun i => fillBias (M i)) (fun T => rowSampler (P S) T w)
  have hE : E = (fun S => tv (EffectSampler.target M S) (Q S)) := by
    funext S
    unfold E rowLaw
    rw [state_absorb_singles hσ hL hd]
    rfl
  rw [hE]
  obtain ⟨hi,he⟩ := shifted_transfer σ L d w (common M) A
  refine EffectSampler.actual_mean hi he.le ?_ ?_
  · intro x
    have hm : Measurable (fun S : Ensemble σ L d => A * embed S) :=
      measurable_const.mul measurable_embed
    unfold Q maskedLaw
    simp only [push]
    refine Finset.measurable_sum _ (fun T _ => measurable_const.mul ?_)
    exact Finset.measurable_sum _ (fun z _ =>
      ((CycleCircuit.measurable_rowSampler (univ \ T) w z).comp hm).mul measurable_const)
  · intro S
    rw [EffectSampler.target,hybridNoisyBorn_eq_product,state_absorb_singles hσ hL hd]
    exact common_mask_tv (common_bounds M) (common_le M)
      (fun i => (channel_bounds (M i)).1.2) (fun i => (channel_bounds (M i)).2)
      (P S) (fun T => rowSampler (P S) T w)

theorem ideal_product_basis (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ {L m : ℕ} [Nonempty (Site L)], 2 ≤ L → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → 1 ≤ ε*m →
    ∀ (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
    let M := BasisTrace.rotated N V
    let g := common M
    let w := rows L K m
    let μ := productHaar (Index σ L d)
    let E := fun S => tv (BasisTrace.law N V (state σ L d (embed S)))
      (rowLaw M g w (state σ L d (embed S)))
    Z * log (2/ε) ≤ ↑(L*L) * g →
    Integrable E μ ∧ (∫ S, E S ∂μ) ≤ retainedError σ L d w g ∧
      retainedError σ L d w g ≤ ε/2 := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  refine ⟨K,Z,hk,hZ,?_⟩
  intro σ hσ L m _ hL ε he he' hm N V M g w μ E hr
  have hs := cyclic_ideal hσ hL (by omega : 4 ≤ d) M w
  have hg := common_bounds M
  refine ⟨?_,?_,CyclePrecision.ideal_budget (H hσ) hK (by omega) hg.1 hg.2 he hm
    ((hz ε he he').trans hr)⟩
  · simp only [E,BasisTrace.law_eq_hybrid]
    exact hs.1
  · simp only [E,BasisTrace.law_eq_hybrid]
    exact hs.2

end
end Paper.Heterogeneous
