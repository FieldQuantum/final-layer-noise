import Paper.ReviewSlideCyclicBranch

/-!
# Keeping exterior gates during the completion of a cut

A retained location can contribute to the exterior record. In that case
its original gate belongs to the preparation circuit, and the completed
circuit has the independent copy at the same location (arXiv SM 2413).
-/

set_option autoImplicit false

namespace Paper.NewGeometry

open Finset MeasureTheory Paper.Circuit Paper.CycleCircuit Paper.HaarMeasure
open Paper.ReviewSlideCyclic.Projector
open Paper.ReviewSlide.Cut (joint weight)
open scoped Classical

noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}
  (P : ShellCut.Cut σ L d) {E R : Finset (Site L)}

/-- The original draw is still used at every exterior ancestor,
including locations that are geometrically retained. -/
theorem exterior_reuse (he : Disjoint E P.region) (t : Draw σ L d)
    (k : Index σ L d) (hk : ancestor E k) :
    k ∈ preceding P E ∧ k ∉ terminal P ∧ external P t k = original t k ∧
      completed P t k = t (Sum.inr k) := by
  obtain ⟨a,ha,hp⟩ := hk
  have hn : ¬ live P k := fun h =>
    disjoint_left.mp he ha (P.stays k h.1 h.2 a ⟨a,mem_singleton_self _,hp⟩)
  have hrel : ancestor (P.allowed ∪ E) k := ⟨a,mem_union_right _ ha,hp⟩
  refine ⟨?_,?_,by simp [external,original,hn],by simp [completed,hn]⟩
  · exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hrel⟩,
      by simp [hn]⟩
  · intro h
    have hh := List.mem_filter.mp h
    exact hn ⟨P.index_mem.mp hh.1,of_decide_eq_true hh.2⟩

/-- With the original exterior probability as weight, the fresh completed
circuit gives the pointwise joint law, even for a zero-probability record.
The two gate tables have the product Haar distribution. -/
theorem original_weight (he : Disjoint E P.region) (hr : R ⊆ P.allowed) :
    MeasurePreserving (fun t : Draw σ L d => (external P t, completed P t))
      (circuitHaar (Two σ L d)) ((circuitHaar (Index σ L d)).prod (circuitHaar (Index σ L d))) ∧
    ∀ (t : Draw σ L d) (e : ↥E → Bool) (z : ↥R → Bool),
      joint E e R z (state σ L d (original t)) =
        weight E e (state σ L d (original t)) *
          branch P E R e (external P t) (completed P t) z := by
  refine ⟨independent P,fun t e z => ?_⟩
  rw [replacement P t he e hr z, record P t he e]
  exact congrFun (factor P E R he e (external P t) (completed P t)) z

end
end Paper.NewGeometry
