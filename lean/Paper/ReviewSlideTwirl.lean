import Paper.ReviewSlideGeometry
import Paper.CycleCircuitLocalTwirl

/-!
# Embedding the active subsystem into its full rectangle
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

variable {L d K r : ℕ}

open Paper.ShellCut (imagePart localList localList_inside)

variable {W : Type} [DecidableEq W] [Fintype W]
/-- Transfer each active-register sum to the corresponding physical box.
The full rectangle may contain sites absent from the active register. -/
theorem local_mass (B : Box L d K) (tag : W → Fin r) (φ : W → Point)
    (hφ : Function.Injective φ) (U : Finset W)
    (e : ℕ → W × W) (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (marks : Fin r → Set (Set W)) (i : Fin r)
    (hV : imagePart tag φ univ i ⊆ B.points)
    (hes : localList tag φ e t i = B.sequence)
    (hr : ∀ H ∈ permitted tag (fun j => {e j}) t marks i, B.reaches (H.val.image φ)) :
    (∑ H ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i H) ≤
      B.restricted (imagePart tag φ U i) := by
  let V := imagePart tag φ univ i
  let X := imagePart tag φ U i
  let R := permitted tag (fun j => {e j}) t marks i
  have hU : X ⊆ V := image_subset_image (filter_subset_filter _ (subset_univ _))
  let g : Piece tag i → Labels := fun H => H.val.image φ
  have hinj : Function.Injective g := fun _ _ heq => Subtype.ext (image_injective hφ heq)
  have hsub : R.image g ⊆ B.points.powerset.filter B.reaches := by
    intro S hS
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr
      ((image_subset_image (mem_powerset.mp H.2)).trans hV),hr _ hH⟩
  let w := flowList B.points B.sequence (seedPts B.points X)
  have heq (H : Piece tag i) : localWeight tag U e t i H = w (g H) := by
    rw [localWeight_eq_flowList tag U e t inside i φ (fun _ _ _ _ => @hφ _ _)]
    change flowList V (localList tag φ e t i) (seedPts V X) (g H) = _
    rw [flowList_subset_eq hU hV _ (localList_inside tag φ e t inside i), hes]
  calc
    _ = ∑ H ∈ R.image g, w H := by
      rw [sum_image hinj.injOn]
      exact sum_congr rfl (fun H _ => heq H)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun H hH _ =>
      flowList_nonneg _ (fun S _ => seedPts_nonneg _ _ S) H (mem_filter.mp hH).1


end
end Paper.ReviewSlide
