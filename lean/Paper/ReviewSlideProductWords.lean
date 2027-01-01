import Paper.ReviewSlideLocalWords

/-!
# The product of restricted coefficients multiplies a single joint square
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section


namespace Plan
open Words Paper.ShellCut
variable {L d K r : ℕ}
variable (P : Plan L d K r) (M : Finset (Site L)) (a : P.Pattern M) (h : Nonempty P.Wire)

theorem product_pattern {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ψ : Ξ → Config P.Wire → P.Aux → ℂ)
    (hn : ∀ u, ∑ x, ∑ b, ‖ψ u x b‖ ^ 2 = 1)
    (hm : ∀ x b, Measurable (fun u => ψ u x b)) :
    ∑ p, selected P.relaxedSites P.marks (P.family M a) p *
      heisAvg μ ψ (P.sign M a) P.activeList 0 p =
    ∫ ξ, ∑ q : ∀ i, Part P.tag i, (∏ i, P.partCoeff M a h i (q i)) *
      (jointDensity (ψ ξ) * jointPauli (joinWord P.tag q) (P.sign M a)).trace.re ^ 2 ∂μ := by
  rw [P.fixed_pattern M h μ ψ hn hm a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  symm
  refine Fintype.sum_equiv (equivalence P.tag).symm _ _ fun q => ?_
  rw [←P.product_restricted M a h q]
  rfl

theorem separated_bound (q : ∀ i, Part P.tag i) :
    0 ≤ (∏ i, P.partCoeff M a h i (q i)) ∧
    (∏ i, P.partCoeff M a h i (q i)) ≤
      ∑ H ∈ goodChoices (P.accepted h),
        (∏ i, localWeight P.tag P.relaxedSites (P.edge h) P.activeList.length i (H i)) *
        ∏ i, swapCoeff (H i).val (q i).val := by
  rw [←P.product_restricted M a h q]
  have hh := P.restricted_comparison M h a (joinWord P.tag q)
  refine ⟨hh.1,hh.2.1.trans_eq ?_⟩
  rw [admissible,sum_filter]
  have ha : goodChoices (P.accepted h) =
      univ.filter (fun H => H ∈ goodChoices (P.accepted h)) := by ext; simp
  conv_rhs => rw [ha,sum_filter]
  refine Fintype.sum_equiv (splitEquiv P.tag) _ _ ?_
  intro H
  rw [w,interleaved P.tag _ _ _ (P.inside h),Words.split_swap P.tag H (joinWord P.tag q),split_join]
  rfl

end Plan

end
end Paper.ReviewSlide
