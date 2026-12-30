import Paper.EffectSampler
import Paper.CyclePrecisionMean

/-!
# Mean error for the same numerical gate and effect tables

The dominating function is integrable under product SU(4) Haar. It does
not depend on the choice of gate replies. An ordinary mean error bound
then follows for every measurable choice of those replies.
-/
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
noncomputable section

abbrev Samples (L : ℕ) := (Site L → Bool) → ℝ

def envelope (K m : ℕ) (γ : ℝ) (W : Gates σ L d) (S : Ensemble σ L d) : ℝ :=
  retainedTV σ L d (rows L K (512*m)) γ (W * embed S) +
    ↑(L*L)*(140 / (2:ℝ)^bits (L*L) (512*m))

theorem envelope_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hε : 0 < ε) (hm : 1 ≤ ε*m)
    (hz : log (4*C/ε)/c ≤ ↑(L*L)*γ) (W : Gates σ L d) :
    Integrable (envelope K m γ W) (productHaar (Index σ L d)) ∧
      (∫ S, envelope K m γ W S ∂productHaar (Index σ L d)) ≤ ε := by
  have hm' : 1 ≤ ε * (↑(512*m:ℕ) : ℝ) := by push_cast; linarith
  have hi := CyclePrecision.ideal_budget h hK hL hγ.1 hγ.2 hε hm' hz
  have hb := finite_budget (L*L) hε hm
  obtain ⟨hf,he⟩ := shifted_transfer σ L d (rows L K (512*m)) γ W
  refine ⟨hf.add (integrable_const _), ?_⟩
  unfold envelope
  rw [integral_add hf (integrable_const _), he, integral_const]
  simp [-Nat.cast_mul]
  linarith only [hi, hb]

def target (M : Site L → QubitChannel) (S : Ensemble σ L d) : Samples L :=
  hybridNoisyBorn M (state σ L d (embed S))

theorem target_measurable (M : Site L → QubitChannel) (x : Site L → Bool) :
    Measurable (fun S : Ensemble σ L d => target M S x) := by
  unfold target hybridNoisyBorn
  apply Complex.continuous_re.measurable.comp
  refine Finset.measurable_sum _ (fun a _ => Finset.measurable_sum _ (fun b _ => ?_))
  have hm (y : Config (Site L)) :=
    (state_continuous σ L d y).measurable.comp measurable_embed
  exact ((continuous_star.measurable.comp (hm a)).mul measurable_const).mul (hm b)

theorem actual_mean {Q : Ensemble σ L d → Samples L} {G : Ensemble σ L d → ℝ}
    (hg : Integrable G (productHaar (Index σ L d)))
    (he : (∫ S, G S ∂productHaar (Index σ L d)) ≤ ε)
    (hq : ∀ x, Measurable fun S => Q S x)
    (h : ∀ S, tv (target M S) (Q S) ≤ G S) :
    Integrable (fun S => tv (target M S) (Q S)) (productHaar (Index σ L d)) ∧
      (∫ S, tv (target M S) (Q S) ∂productHaar (Index σ L d)) ≤ ε := by
  have hm : Measurable (fun S => tv (target M S) (Q S)) := by
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    exact continuous_abs.measurable.comp ((target_measurable M x).sub (hq x))
  have hi : Integrable (fun S => tv (target M S) (Q S)) (productHaar (Index σ L d)) := by
    refine hg.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun S => ?_)
    have hp : 0 ≤ tv (target M S) (Q S) :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [Real.norm_of_nonneg hp]
    exact h S
  exact ⟨hi,(integral_mono hi hg h).trans he⟩

end
end Paper.EffectSampler
