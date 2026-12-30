import Paper.ReviewSlideCyclicVector
import Paper.ReviewSlideCyclicPattern

/-!
# Two-copy moment at each positive exterior record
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

namespace Projector
open Paper.ReviewSlide.Cut (weight)
variable (P : ShellCut.Cut σ L d) (E : Finset (Site L)) (e : ↥E → Bool) (U : Table σ L d)

theorem branch_moment (he : Disjoint E P.region) (hp : 0 < weight E e (before P E U))
    (R : Finset (Site L)) (A : Finset (Finset ↥R)) :
    Slice.moment (circuitHaar (Index σ L d)) A (branch P E R e U) =
      ∑ T ∈ A, ∫ G,
        ((innerState (run P G (vector P E e U))
          (applyZ (T.image Subtype.val) (run P G (vector P E e U)))).re)^2
        ∂circuitHaar ↥P.retained := by
  refine sum_congr rfl fun T _ => ?_
  let f := fun G => ((innerState (run P G (vector P E e U))
    (applyZ (T.image Subtype.val) (run P G (vector P E e U)))).re)^2
  have hc : Continuous f := by
    have h : f = fun G => walsh (branch P E R e U (extend P G)) T ^ 2 := by
      funext G
      rw [branch_z P E e U he hp, left_inverse]
    rw [h]
    exact ((Slice.continuous_walsh (branch_continuous P E R e U) T).pow 2).comp
      (extend_continuous P)
  refine Eq.trans ?_ (mp_integral_comp (retained_draws P) hc.measurable)
  exact integral_congr_ae (Filter.Eventually.of_forall fun W =>
    congrArg (fun x : ℝ => x^2) (branch_z P E e U he hp W R T))

end Projector

end
end Paper.ReviewSlideCyclic
