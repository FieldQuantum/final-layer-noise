import Paper.ReviewSlideCyclicPlan
import Paper.ReviewSlideActive

/-!
# The occupied output support at the last physical layer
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

namespace Box
variable {L d K : ℕ} {σ : ℕ → Fin 4} (B : Box L d K)

theorem scheduledJ_le (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) :
    (B.scheduledJ σ).card ≤ idleBound B.b d :=
  (card_le_card inter_subset_right).trans (B.scheduledIdle_le hσ h)

variable (σ : ℕ → Fin 4)

theorem scheduledSupport_sub : B.scheduledSupport σ ⊆ B.allowed.image siteToPoint := image_subset_image sdiff_subset

theorem scheduledSupport_region (h : Regime L d K) : B.scheduledSupport σ ⊆ B.region d := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  refine mem_image_of_mem _ (mem_filter.mpr ⟨B.allowed_sub h ha,?_⟩)
  by_contra hf
  apply hn
  rw [scheduledIdle_mem]
  refine ⟨B.allowed_sub h ha,fun t _ e _ he => ?_⟩
  constructor
  · intro heq
    subst x
    exact hf (farFrom_mono he.2.2.1 (by omega))
  · intro heq
    subst x
    exact hf (farFrom_mono he.2.2.2 (by omega))

end Box

end
end Paper.ReviewSlide
