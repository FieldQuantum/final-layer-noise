import Paper.ReviewSlideCyclicInput

/-!
# The contribution of each fixed idle pattern for every cyclic circuit
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

open Paper.ShellCut

namespace Setup
variable (S : Setup σ L d K r) (M : Finset (Site L)) (h : Nonempty S.cut.Wire)

theorem fixed_pattern {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ψ : Ξ → Config S.cut.Wire → S.cut.Aux → ℂ)
    (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
    (hm : ∀ x a, Measurable (fun u => ψ u x a)) (a : S.cut.Pattern M) :
    ∑ p, selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a) p *
      heisAvg μ ψ (S.cut.sign M a) S.cut.activeList 0 p =
    ∫ ξ, ∑ q, S.coeff M h a q *
      (jointDensity (ψ ξ) * jointPauli q (S.cut.sign M a)).trace.re ^ 2 ∂μ := by
  have hi (q : Word S.cut.Wire) :=
    measuredSquare_integrable μ ψ hn hm _ (S.cut.sign_bound M a) q
  have hp : ∀ j < S.cut.activeList.length, HaarPass {S.cut.edge h j}
      (heisAvg μ ψ (S.cut.sign M a) S.cut.activeList j) (heisAvg μ ψ (S.cut.sign M a) S.cut.activeList (j+1)) := by
    intro j hj
    rw [Cut.edge,dif_pos hj]
    exact heisAvg_haarPass μ ψ hn hm _ (S.cut.sign_bound M a) S.cut.activeList S.cut.active_proper j hj
  rw [sweep_transport (fun j => {S.cut.edge h j}) _ _ _ hp]
  simp_rw [heisAvg_end, ← measuredSquare_trace ψ]
  rw [integral_finset_sum _ (fun q _ => (hi q).const_mul _)]
  simp only [integral_const_mul,S.coeff_eq M h a]

include h in
theorem uniform_pattern {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ψ : Ξ → Config S.cut.Wire → S.cut.Aux → ℂ)
    (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
    (hm : ∀ x a, Measurable (fun u => ψ u x a)) (a : S.cut.Pattern M) :
    (∑ p, selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a) p *
      heisAvg μ ψ (S.cut.sign M a) S.cut.activeList 0 p) ≤
      ∏ i, (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ) := by
  rw [S.fixed_pattern M h μ ψ hn hm a]
  have hi : Integrable (fun ξ => ∑ q, S.coeff M h a q *
      (jointDensity (ψ ξ) * jointPauli q (S.cut.sign M a)).trace.re ^ 2) μ := by
    simp_rw [← measuredSquare_trace ψ]
    exact integrable_finset_sum _ fun q _ =>
      (measuredSquare_integrable μ ψ hn hm _ (S.cut.sign_bound M a) q).const_mul _
  refine (integral_mono hi (integrable_const _) (fun u => S.mixed_pattern M h
    (jointDensity_pos (ψ u)) (jointDensity_trace (ψ u) (hn u)) a)).trans_eq ?_
  simp

end Setup

end
end Paper.ReviewSlideCyclic
