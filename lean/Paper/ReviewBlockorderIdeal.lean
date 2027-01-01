import Paper.LiteralScale
import Paper.ArticleWindow
import Paper.EffectMean
import Paper.BasisTrace
import Paper.SquareFarExpansion

/-!
# S5 on a general cyclic schedule

The reference law is the diagonal of the physical product-channel output.
The exact-arithmetic sampler uses the ordered effect basis.  Its mean
error is bounded before mixing over the loss masks.  The circuit
measure in the conclusion is the product of special unitary Haar laws.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.CyclePrecision (Ensemble)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (Samples target)
open Paper.BasisTrace (noisyState pureDensity)

variable {σ : ℕ → Fin 4} {L d w : ℕ}
noncomputable section

/-- Identification of the effect- and state-based readout probabilities. -/
theorem physical {I : Type} [Fintype I] [DecidableEq I] (N : QubitChannel)
    (ψ : State I) (x : I → Bool) :
    (noisyState (fun _ => N) (pureDensity ψ) (configBoolEquiv I x) (configBoolEquiv I x)).re =
      noisyBorn N ψ x :=
  BasisTrace.computational_entry (fun _ => N) ψ x

def rotation (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (N : QubitChannel) :
    Gates σ L d :=
  absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) (fun _ => eigenUnitary N)

def rotatedBorn (N : QubitChannel) (U : Gates σ L d) : Samples L :=
  bornProb (applyAllSingles (fun _ => eigenUnitary N) (state σ L d U))

theorem rotatedBorn_eq (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (N : QubitChannel) (U : Gates σ L d) :
    rotatedBorn N U = born σ L d (rotation hσ hL hd N * U) := by
  unfold rotatedBorn
  rw [state_absorb_singles hσ hL hd]
  rfl

def ideal (N : QubitChannel) (w : ℕ) (S : Ensemble σ L d) : Samples L :=
  push (fun A : Finset (Site L) => maskWeight (gammaEff N) A)
    (fun A => push (rowSampler (rotatedBorn N (embed S)) (univ \ A) w)
      (fillKernel (fillBias N) A))

theorem exact_law (N : QubitChannel) (S : Ensemble σ L d) :
    target (fun _ => N) S =
      push (fun A : Finset (Site L) => maskWeight (gammaEff N) A)
        (fun A => push (marginalDist (rotatedBorn N (embed S)) (univ \ A))
          (fillKernel (fillBias N) A)) := by
  funext x
  rw [target, hybridNoisyBorn_const, noisyBorn_eq_mask_mixture, powerset_univ, push]
  refine sum_congr rfl fun A _ => ?_
  rw [push_marginalDist_fillKernel, mul_assoc]
  rfl

theorem ideal_pointwise (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (N : QubitChannel) (w : ℕ) (S : Ensemble σ L d) :
    tv (target (fun _ => N) S) (ideal N w S) ≤
      retainedTV σ L d w (gammaEff N) (rotation hσ hL hd N * embed S) := by
  obtain ⟨hg,hq⟩ := Heterogeneous.channel_bounds N
  have hn (A : Finset (Site L)) : 0 ≤ maskWeight (gammaEff N) A :=
    mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg (sub_nonneg.mpr hg.2) _)
  rw [exact_law, ideal, retainedTV, ← rotatedBorn_eq hσ hL hd]
  exact tv_readout hn _ _ _ (fun A => fillKernel_stochastic hq.1 hq.2 A)

theorem ideal_measurable (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (N : QubitChannel) (w : ℕ) (x : Site L → Bool) :
    Measurable (fun S : Ensemble σ L d => ideal N w S x) := by
  have h : Measurable (fun S : Ensemble σ L d => rotation hσ hL hd N * embed S) :=
    measurable_const.mul measurable_embed
  simp only [ideal, push, rotatedBorn_eq hσ hL hd]
  refine Finset.measurable_sum _ (fun A _ => measurable_const.mul ?_)
  exact Finset.measurable_sum _ (fun z _ =>
    ((measurable_rowSampler (univ \ A) w z).comp h).mul measurable_const)

theorem ideal_mean (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (N : QubitChannel) (w : ℕ) :
    Integrable (fun S => tv (target (fun _ => N) S) (ideal N w S))
      (productHaar (Index σ L d)) ∧
    (∫ S, tv (target (fun _ => N) S) (ideal N w S) ∂productHaar (Index σ L d)) ≤
      retainedError σ L d w (gammaEff N) := by
  obtain ⟨hi,he⟩ := shifted_transfer σ L d w (gammaEff N) (rotation hσ hL hd N)
  exact EffectSampler.actual_mean hi he.le (ideal_measurable hσ hL hd N w)
    (ideal_pointwise hσ hL hd N w)

/-- The same constants work for every channel, every cyclic schedule,
and every short window. -/
theorem ideal_uniform (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ {L w : ℕ}, 1 ≤ w → w ≤ L/4 →
      ∀ N : QubitChannel,
      (∫ S, tv (noisyBorn N (state σ L d (embed S))) (ideal N w S)
        ∂productHaar (Index σ L d)) ≤
      C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*gammaEff N))) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ L w hw hs N
  have hg := (Heterogeneous.channel_bounds N).1
  exact (ideal_mean hσ (by omega : 2 ≤ L) (by omega : 4 ≤ d) N w).2.trans
    ((H hσ).short L w _ (by omega) hs hg.1 hg.2)

end
end Paper.ReviewBlockorder
