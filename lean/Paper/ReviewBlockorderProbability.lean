import Paper.ReviewBlockorderBroadcast

/-!
# Probability and exact full-history identities

No lower bound on a conditional probability is needed, even after
rotation. The one-site lattice is included in the exact-law statement.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
open Paper.CycleCircuit Paper.CyclePrecision Paper.EffectSampler
open Paper.SpecialUnitary (embed)
open Paper.BasisTrace (pureDensity pureDensity_trace rotation_pureDensity rotation_unitary)
open Paper.MainTheorems (rowSampler_sum_one rowSampler_nonneg)
variable {σ : ℕ → Fin 4} {L d w : ℕ}

theorem rotated_sum (N : QubitChannel) (U : Gates σ L d) :
    ∑ x, rotatedBorn N U x = 1 := by
  refine bornProb_sum _ ?_
  apply Complex.ofReal_injective
  rw [← pureDensity_trace,← rotation_pureDensity,Matrix.trace_mul_cycle,
    (rotation_unitary _).1,one_mul,pureDensity_trace,state_normalized]

theorem ideal_full (N : QubitChannel) (S : Ensemble σ L d) (hw : L ≤ w) :
    ideal N w S = noisyBorn N (state σ L d (embed S)) := by
  have h (x) : 0 ≤ rotatedBorn N (embed S) x := bornProb_nonneg _ _
  change ideal N w S = target (fun _ => N) S
  rw [exact_law,ideal]
  simp only [AdaptiveWindow.full_history hw h (rotated_sum N (embed S))]

theorem ideal_probability (N : QubitChannel) (S : Ensemble σ L d) (w : ℕ) :
    (∀ x, 0 ≤ ideal N w S x) ∧ ∑ x, ideal N w S x = 1 := by
  obtain ⟨hg,hq⟩ := Heterogeneous.channel_bounds N
  have hm (A : Finset (Site L)) : 0 ≤ maskWeight (gammaEff N) A :=
    mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg (sub_nonneg.mpr hg.2) _)
  have hp (x) : 0 ≤ rotatedBorn N (embed S) x := bornProb_nonneg _ _
  have hk (A : Finset (Site L)) := fillKernel_stochastic hq.1 hq.2 A
  constructor
  · exact fun x => sum_nonneg fun A _ => mul_nonneg (hm A)
      (sum_nonneg fun y _ => mul_nonneg (rowSampler_nonneg hp _ w y) ((hk A).1 y x))
  · unfold ideal push
    rw [sum_comm,← Finset.powerset_univ,← mask_normalized (I := Site L) (gammaEff N)]
    refine sum_congr rfl fun A _ => ?_
    rw [← mul_sum,sum_comm]
    simp_rw [← mul_sum,(hk A).2,mul_one]
    rw [rowSampler_sum_one hp (rotated_sum N (embed S)),mul_one]

theorem output_probability (o : EffectSampler.Service σ L d) (K m w : ℕ) :
    (∀ x, 0 ≤ output o K m w x) ∧ ∑ x, output o K m w x = 1 :=
  ⟨LabelWords.empirical_nonneg _,LabelWords.empirical_sum _⟩

end Paper.ReviewBlockorder
