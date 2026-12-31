import Paper.NewFiniteAverage
import Paper.RouteEstimatesHaar
import Paper.BasisTrace

/-!
# SM S11. Readout on the connected rectangular ensemble

Use the actual product Haar law on the rectangular schedule. The target
is the physical Born law for a qubit channel, including the eigenbasis
rotation. No depth threshold or average-case sampling guarantee enters
the comparison of the finite-size error statistics.
-/

set_option autoImplicit false
namespace Paper.NewFinite
open Finset MeasureTheory Paper.RouteEstimates.Rectangle Paper.ObservableMean
open Paper.Circuit Paper.ChannelsConcrete
open Paper.BasisTrace (pureDensity_trace rotation_pureDensity rotation_unitary)
open Paper.SpecialUnitary (productHaar)
open FinalLayer (tv push maskWeight Config)
noncomputable section

variable {r c d : ℕ}

/-- Ideal distribution in the effect eigenbasis. -/
def measured (N : QubitChannel) (U : Ensemble r c d) : Law r c :=
  bornProb (applyAllSingles (fun _ => eigenUnitary N) (state r c d U))

theorem measured_sum (N : QubitChannel) (U : Ensemble r c d) :
    ∑ x, measured N U x = 1 := by
  have h : normSqState (state r c d U) = 1 := by
    rw [state,applyGateList_normSq,ketZero_normSq]
    intro g hg
    simp only [zipGates,List.mem_map,List.mem_finRange,true_and] at hg
    obtain ⟨k,rfl⟩ := hg
    exact (proper (List.get_mem _ k)).1
  refine bornProb_sum _ ?_
  apply Complex.ofReal_injective
  rw [← pureDensity_trace,← rotation_pureDensity,Matrix.trace_mul_cycle,
    (rotation_unitary _).1,one_mul,pureDensity_trace,h]

theorem measured_measurable (N : QubitChannel) (r c d : ℕ) (x : Cell r c → Bool) :
    Measurable (fun U : Ensemble r c d => measured N U x) := by
  have ha (a : Config (Cell r c)) :
      Measurable (fun U : Ensemble r c d => state r c d U a) :=
    (CycleCircuit.gateList_continuous (gates r c d).get (List.finRange _)
      (fun _ => ketZero (Cell r c)) (fun _ => continuous_const) a).measurable.comp
      SpecialUnitary.measurable_embed
  unfold measured bornProb
  simp_rw [applyAllSingles_apply]
  refine Measurable.pow_const (Measurable.norm ?_) 2
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul (ha a)

theorem exact_law (N : QubitChannel) (U : Ensemble r c d) :
    noisyBorn N (state r c d U) =
      push (maskWeight (gammaEff N)) (target (measured N U) (fillBias N)) := by
  funext x
  rw [noisyBorn_eq_mask_mixture,powerset_univ,push]
  refine sum_congr rfl fun S _ => ?_
  simp only [target,retained,measured,push_marginalDist_fillKernel,mul_assoc]

/-- The noisy output comparison for arbitrary rectangular dimensions,
depth and window. Both TV distances average over circuits after taking
absolute values. The final equality locates the entire loss of TV at
the step that marginalizes out the mask. -/
theorem readout (N : QubitChannel) (r c d w : ℕ) :
    let ν := productHaar (Index r c d)
    let μ := maskWeight (I := Cell r c) (gammaEff N)
    let q := fillBias N
    let P := fun U : Ensemble r c d => measured N U
    let out := fun U => tv (noisyBorn N (state r c d U)) (push μ (approxLaw (P U) w q))
    let ret := fun U => mean μ (conditionalTV (P U) w)
    let shift := fun U => predictionSum (P U) μ w
    let gap := fun U => overlap μ (target (P U) q) (approxLaw (P U) w q)
    (∑ S, μ S) = 1 ∧ Integrable out ν ∧ Integrable ret ν ∧ Integrable shift ν ∧
    Integrable gap ν ∧
    (∫ U, out U ∂ν) ≤ (∫ U, ret U ∂ν) ∧ (∫ U, ret U ∂ν) ≤ (∫ U, shift U ∂ν) ∧
    (∫ U, shift U ∂ν) = (∑ i, ∫ U, mean μ (fun S => delta (P U) S w i) ∂ν) ∧
    (∫ U, ret U ∂ν) = (∫ U, out U ∂ν) + ∫ U, gap U ∂ν := by
  intro ν μ q P out ret shift gap
  have h := Heterogeneous.channel_bounds N
  have he : out = fun U => outputTV (P U) μ w q := by
    funext U
    unfold out outputTV
    rw [exact_law]
  rw [he]
  exact ⟨bernoulli_sum _,average ν (measured_measurable N r c d)
    (fun _ _ => bornProb_nonneg _ _) (measured_sum N) w (bernoulli_nonneg h.1) h.2⟩

end
end Paper.NewFinite
