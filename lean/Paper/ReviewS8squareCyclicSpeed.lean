import Paper.ReviewS8squareCyclicSpread

/-!
# A pathwise Manhattan light cone for any sequence of layers
-/

set_option autoImplicit false
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section


variable {σ : ℕ → Fin 4} {L d a n : ℕ} {V P : Finset (Site L)} {S : ℕ → Labels}

def reverseSlice (σ : ℕ → Fin 4) (V P : Finset (Site L)) (d a n : ℕ) :=
  (forwardLayersPts σ V P d a n).reverse

theorem reverseSlice_add (σ : ℕ → Fin 4) (V P : Finset (Site L)) (d a m n : ℕ) :
    reverseSlice σ V P d a (m+n) =
      reverseSlice σ V P d (a+m) n ++ reverseSlice σ V P d a m := by
  rw [reverseSlice,forwardLayersPts_add,List.reverse_append]
  rfl

theorem Trace.speed (h : Trace (reverseSlice σ V P d a n) S) :
    ∀ y ∈ S (reverseSlice σ V P d a n).length, ∃ x ∈ S 0, ptDist x y ≤ n := by
  induction n generalizing S with
  | zero =>
    intro y hy
    exact ⟨y,hy,by unfold ptDist natDist; omega⟩
  | succ n ih =>
    rw [reverseSlice_add] at h ⊢
    rw [List.length_append]
    intro y hy
    obtain ⟨z,hz,hzy⟩ := ih h.right _ hy
    have hm := layerEdgesPts_matching σ V P d (a+n)
    have hdis : (layerEdgesPts σ V P d (a+n)).reverse.Pairwise fun e f =>
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
      rw [List.pairwise_reverse]
      exact List.Pairwise.imp (fun he =>
        ⟨he.1.symm,he.2.2.1.symm,he.2.1.symm,he.2.2.2.symm⟩) hm.2
    have hsingle : reverseSlice σ V P d (a+n) 1 = (layerEdgesPts σ V P d (a+n)).reverse := by
      simp [reverseSlice,forwardLayersPts,List.range_succ]
    have hleft := h.left
    rw [hsingle] at hleft hz
    obtain ⟨x,hx,hxz⟩ := hleft.one_layer (fun _ he => hm.1 _ (List.mem_reverse.mp he)) hdis z hz
    exact ⟨x,hx,(ptDist_triangle x z y).trans (by omega)⟩

theorem Trace.slice_subset (h : Trace (reverseSlice σ V P d a n) S)
    (h₀ : S 0 ⊆ V.image siteToPoint) :
    S (reverseSlice σ V P d a n).length ⊆ V.image siteToPoint := by
  refine h.subset h₀ fun e he => ?_
  have hin := ReviewSlide.Box.scheduledInsideAll σ V P d a n e (List.mem_reverse.mp he)
  exact ⟨hin.1,hin.2.1⟩


end
end Paper.ReviewS8squareCyclic
