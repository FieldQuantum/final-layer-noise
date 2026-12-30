import Paper.EmpiricalObserved
import Mathlib.Data.Matrix.Rank

/-!
# The coordinate rows of a purified binary frame

For the measured wires, the rank of the projected directions is the
dimension of the span of the corresponding rows of the frame. The frame
may have more generators than measured wires, including the auxiliary
ones introduced by maximally mixed replacements.
-/

set_option autoImplicit false

namespace Paper.Empirical.Suffix
open Finset Paper.Circuit Paper.Sampler Paper.Empirical.Binary
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype I]

def coordRow (M : I → V → F) (i : V) : I → F := fun j => M j i

def rowSpan (M : I → V → F) (A : Finset V) :=
  Submodule.span F (coordRow M '' (A : Set V))

omit [DecidableEq V] in
theorem observed_rows (M : I → V → F) (A : Finset V) :
    observedRank (Submodule.span F (Set.range M)) A = Module.finrank F (rowSpan M A) := by
  let N : Matrix (↥A) I F := Matrix.of fun i j => M j i.val
  let r : (V → F) →ₗ[F] (↥A → F) :=
    ⟨⟨fun s i => s i.val,by intros; rfl⟩,by intros; rfl⟩
  have he : LinearMap.range (project (Submodule.span F (Set.range M)) A) =
      Submodule.map r (Submodule.span F (Set.range M)) := by
    ext y
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s.val,s.property,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,hs⟩,rfl⟩
  rw [observedRank,he,Submodule.map_span,← Set.range_comp]
  change Module.finrank F (Submodule.span F (Set.range N.col)) = _
  rw [← Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_row]
  have hh : Set.range N.row = coordRow M '' (A : Set V) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [hh]
  rfl

omit [Fintype I] [DecidableEq V] in
theorem rowSpan_map {E : Type} (M : I → E → F) (f : V ↪ E) (A : Finset V) :
    rowSpan M (A.map f) = rowSpan (fun j => M j ∘ f) A := by
  unfold rowSpan
  rw [coe_map,Set.image_image]
  rfl

omit [DecidableEq V] in
theorem observed_map {E : Type} (M : I → E → F) (f : V ↪ E) (A : Finset V) :
    observedRank (Submodule.span F (Set.range M)) (A.map f) =
      Module.finrank F (rowSpan (fun j => M j ∘ f) A) := by
  classical
  rw [observed_rows,rowSpan_map]

theorem observed_dependent (M : I → V → F) (A : Finset V) (i : V) :
    observedRank (Submodule.span F (Set.range M)) (insert i A) =
      observedRank (Submodule.span F (Set.range M)) A ↔ coordRow M i ∈ rowSpan M A := by
  rw [observed_rows,observed_rows]
  have he : rowSpan M (insert i A) = Submodule.span F (insert (coordRow M i)
      (coordRow M '' (A : Set V))) := by simp [rowSpan,Set.image_insert_eq]
  have hle : rowSpan M A ≤ rowSpan M (insert i A) := by
    rw [he]
    exact Submodule.span_mono (Set.subset_insert _ _)
  constructor
  · intro hr
    rw [Submodule.eq_of_le_of_finrank_le hle hr.le,he]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro h
    have : rowSpan M (insert i A) ≤ rowSpan M A := by
      rw [he,Submodule.span_le]
      exact Set.insert_subset h Submodule.subset_span
    rw [le_antisymm this hle]

end
end Paper.Empirical.Suffix
