import Paper.EffectService
import Paper.EffectResult
import Paper.CyclePrecisionFixed

/-!
# Worst gate-answer error at a fixed local readout

Fix the numerical effects before drawing the circuit. Take the supremum
over all signed dyadic gate replies, including all encoding widths. This
gives a measurable upper bound even when a gate service can choose its
legal answers by a nonmeasurable rule.
-/

set_option autoImplicit false
namespace Paper.EffectSampler
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.CycleCircuit Paper.EffectPrecision Paper.Heterogeneous
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble Raw)
open Paper.OracleInput (bits gateBits Dyad Encoded EncodedCode ValidCode)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K m A B T j : ℕ} {U : Gates σ L d}
  {M : Site L → QubitChannel} {z : Raw σ L d} {a : Effects L} {ε : ℝ}

private theorem longer {x : Dyad} (h : Encoded A x) (hab : A ≤ B) : Encoded B x := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hab
  exact ⟨h.1.trans_le hp,h.2.trans_le hp⟩

theorem Supplied.extend (h : Supplied U M A m z a) (hab : A ≤ B) : Supplied U M B m z a :=
  ⟨h.gates,fun k x y => ⟨longer (h.words k x y).1 hab,longer (h.words k x y).2 hab⟩,
    h.effects,fun i => ⟨longer (h.sizes i).1 hab,longer (h.sizes i).2.1 hab,
      longer (h.sizes i).2.2.1 hab,longer (h.sizes i).2.2.2 hab⟩⟩

/-- A witness for the positivity of a common error bound at circuits
whose gate entries may require more digits than the original replies. -/
theorem Supplied.other_gates (h : Supplied U M A m z a) (V : Gates σ L d)
    (hab : A ≤ B) (hp : request d (L*L) m + 2 ≤ B) :
    ∃ v : Raw σ L d, Supplied V M B m v a := by
  let p := request d (L*L) m
  let v : Raw σ L d := fun k x y =>
    (RawEffect.witness p ((V k).val x y).re,RawEffect.witness p ((V k).val x y).im)
  refine ⟨v,fun _ _ _ => ⟨RawEffect.witness_valid p _,RawEffect.witness_valid p _⟩,
    ?_,h.effects,(h.extend hab).sizes⟩
  intro k x y
  have hn : ‖(V k).val x y‖ ≤ 2 :=
    (HaarMeasure.unitary_entry_norm_le_one (V k) x y).trans (by norm_num)
  exact ⟨longer (RawEffect.witness_encoded p ((Complex.abs_re_le_norm _).trans hn)) hp,
    longer (RawEffect.witness_encoded p ((Complex.abs_im_le_norm _).trans hn)) hp⟩

theorem target_probability (M : Site L → QubitChannel) (S : Ensemble σ L d) :
    (∀ x, 0 ≤ target M S x) ∧ ∑ x, target M S x = 1 := by
  unfold target
  constructor
  · intro x
    rw [hybridNoisyBorn_eq_product]
    exact sum_nonneg fun _ _ => mul_nonneg (bornProb_nonneg _ _)
      (prod_nonneg fun _ _ => (local_stochastic (channel_bounds _).1 (channel_bounds _).2).1 _ _)
  · have ht := congrArg Complex.re (BasisTrace.noisyState_trace M
      (BasisTrace.pureDensity (state σ L d (embed S))))
    rw [BasisTrace.pureDensity_trace,Complex.ofReal_re,state_normalized,Matrix.trace,
      ← Equiv.sum_comp (configBoolEquiv (Site L)),Complex.re_sum] at ht
    simp only [← BasisTrace.computational_entry]
    exact ht

theorem law_probability (A K m : ℕ) (z : Raw σ L d) (a : Effects L) :
    (∀ x, 0 ≤ law A K m z a x) ∧ ∑ x, law A K m z a x = 1 :=
  ⟨LabelWords.empirical_nonneg _,LabelWords.empirical_sum _⟩

namespace Service

private theorem check_measurable (M : Site L → QubitChannel) (A m : ℕ)
    (z : Raw σ L d) (a : Effects L) :
    MeasurableSet {S : Ensemble σ L d | Supplied (embed S) M A m z a} := by
  have he (V : Gates σ L d) : Supplied V M A m z a ↔
      (∀ k, ValidCode (gateBits L d (512*m)+10+2) (V k) (z k)) ∧
      (∀ k, EncodedCode A (z k)) ∧
      (∀ i, RawEffect.Answers (bits (L*L) (512*m)+1) (M i) (a i)) ∧
      (∀ i, RawEffect.Encodes A (a i)) :=
    ⟨fun h => ⟨h.gates,h.words,h.effects,h.sizes⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [he]
  rw [Set.setOf_and]
  exact (CyclePrecision.entries_measurable _ z).inter (MeasurableSet.const _)

def contribution (M : Site L → QubitChannel) (a : Effects L) (K m A : ℕ)
    (z : Raw σ L d) (S : Ensemble σ L d) : ℝ := by
  classical
  exact if Supplied (embed S) M A m z a then tv (target M S) (law A K m z a) else 0

def worstAt (M : Site L → QubitChannel) (a : Effects L) (K m A : ℕ)
    (S : Ensemble σ L d) : ℝ := ⨆ z, contribution M a K m A z S

def worst (M : Site L → QubitChannel) (a : Effects L) (K m : ℕ)
    (S : Ensemble σ L d) : ℝ := ⨆ A, worstAt M a K m A S

theorem contribution_measurable (M : Site L → QubitChannel) (a : Effects L)
    (K m A : ℕ) (z : Raw σ L d) : Measurable (contribution M a K m A z) := by
  classical
  refine Measurable.ite (check_measurable _ _ _ _ _) ?_ measurable_const
  refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
  exact continuous_abs.measurable.comp ((target_measurable M x).sub measurable_const)

theorem contribution_bounds (M : Site L → QubitChannel) (a : Effects L)
    (K m A : ℕ) (z : Raw σ L d) (S : Ensemble σ L d) :
    contribution M a K m A z S ∈ Set.Icc (0:ℝ) 1 := by
  unfold contribution
  split
  · obtain ⟨hp,hp'⟩ := target_probability M S
    obtain ⟨hq,hq'⟩ := law_probability A K m z a
    exact ⟨div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num),
      MainTheorems.tv_le_one_of_prob hp hp' hq hq'⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem contribution_le (M : Site L → QubitChannel) (a : Effects L)
    (K m A : ℕ) (z : Raw σ L d) (S : Ensemble σ L d) :
    contribution M a K m A z S ≤ worstAt M a K m A S := by
  apply le_ciSup _ z
  exact ⟨1,by rintro _ ⟨u,rfl⟩; exact (contribution_bounds M a K m A u S).2⟩

theorem worstAt_bounds (M : Site L → QubitChannel) (a : Effects L)
    (K m A : ℕ) (S : Ensemble σ L d) : worstAt M a K m A S ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(contribution_bounds M a K m A default S).1.trans (contribution_le _ _ _ _ _ _ _),
    Real.iSup_le (fun z => (contribution_bounds M a K m A z S).2) zero_le_one⟩

theorem worstAt_mono (M : Site L → QubitChannel) (a : Effects L)
    (K m : ℕ) (S : Ensemble σ L d) : Monotone fun A => worstAt M a K m A S := by
  intro A B hab
  refine Real.iSup_le (fun z => ?_) (worstAt_bounds M a K m B S).1
  by_cases h : Supplied (embed S) M A m z a
  · apply le_trans _ (contribution_le M a K m B z S)
    have h' := h.extend hab
    simp only [contribution,if_pos h,if_pos h',
      law_eq_of_encoded h.words h'.words h.sizes h'.sizes K m,le_refl]
  · simp only [contribution,if_neg h]
    exact (worstAt_bounds M a K m B S).1

theorem worstAt_le (M : Site L → QubitChannel) (a : Effects L)
    (K m A : ℕ) (S : Ensemble σ L d) : worstAt M a K m A S ≤ worst M a K m S := by
  apply le_ciSup _ A
  exact ⟨1,by rintro _ ⟨B,rfl⟩; exact (worstAt_bounds M a K m B S).2⟩

theorem worstAt_integrable (M : Site L → QubitChannel) (a : Effects L) (K m A : ℕ) :
    Integrable (worstAt M a K m A) (productHaar (Index σ L d)) := by
  have hm : Measurable (worstAt (σ := σ) (d := d) M a K m A) :=
    Measurable.iSup fun z => contribution_measurable M a K m A z
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun S => ?_)
  have hs := worstAt_bounds M a K m A S
  rw [Real.norm_of_nonneg hs.1]
  exact hs.2

theorem worst_integrable (M : Site L → QubitChannel) (a : Effects L) (K m : ℕ) :
    Integrable (worst M a K m) (productHaar (Index σ L d)) := by
  have hm : Measurable (worst (σ := σ) (d := d) M a K m) :=
    Measurable.iSup fun A => Measurable.iSup fun z => contribution_measurable M a K m A z
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun S => ?_)
  have hs := (worstAt_bounds M a K m 0 S).1.trans (worstAt_le M a K m 0 S)
  rw [Real.norm_of_nonneg hs]
  exact Real.iSup_le (fun A => (worstAt_bounds M a K m A S).2) zero_le_one

end Service
end
end Paper.EffectSampler
