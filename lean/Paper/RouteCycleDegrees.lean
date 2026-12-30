import Paper.RouteCycleDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Parity at the exterior and after merging faces

The ambient vertex type can be infinite. All degree sums use just the
finite set containing the two endpoints of every edge.
-/
set_option autoImplicit false
namespace Paper.RouteCycle
open Finset

variable {V E W : Type*} [DecidableEq V]

theorem degree_sum (ends : E → V × V) (A : Finset E) (S : Finset V) :
    ∑ x ∈ S, degree ends A x = ∑ e ∈ A,
      ((if (ends e).1 ∈ S then 1 else 0) + (if (ends e).2 ∈ S then 1 else 0)) := by
  unfold degree
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]

/-- Count both ends even if they occur at the same vertex. -/
theorem handshaking (ends : E → V × V) (A : Finset E) (S : Finset V)
    (hs : ∀ e ∈ A, (ends e).1 ∈ S ∧ (ends e).2 ∈ S) :
    ∑ x ∈ S, degree ends A x = A.card + A.card := by
  rw [degree_sum]
  calc
    _ = ∑ _e ∈ A, (1 + 1 : ℕ) := sum_congr rfl fun e he => by
      rw [if_pos (hs e he).1,if_pos (hs e he).2]
    _ = _ := by rw [sum_add_distrib]; simp

def vertices (ends : E → V × V) (A : Finset E) : Finset V :=
  (A.image fun e => (ends e).1) ∪ (A.image fun e => (ends e).2)

theorem ends_mem (ends : E → V × V) {A : Finset E} {e : E} (he : e ∈ A) :
    (ends e).1 ∈ vertices ends A ∧ (ends e).2 ∈ vertices ends A :=
  ⟨mem_union.mpr (Or.inl (mem_image_of_mem _ he)),
   mem_union.mpr (Or.inr (mem_image_of_mem _ he))⟩

theorem exterior_even (ends : E → V × V) (A : Finset E) (ext : V)
    (he : ∀ v, v ≠ ext → Even (degree ends A v)) : Even (degree ends A ext) := by
  let S := (vertices ends A).erase ext
  have hi : ∀ x ∈ vertices ends A, x ∈ insert ext S := by
    intro x hx
    by_cases hg : x = ext
    · exact mem_insert.mpr (.inl hg)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hg,hx⟩))
  have hh := handshaking ends A (insert ext S) fun e ha =>
    ⟨hi _ (ends_mem ends ha).1,hi _ (ends_mem ends ha).2⟩
  rw [sum_insert (show ext ∉ S from not_mem_erase _ _)] at hh
  have ht : Even (degree ends A ext + ∑ x ∈ S, degree ends A x) := ⟨_,hh⟩
  exact (Nat.even_add.mp ht).mpr (even_sum (degree ends A) fun v hv => he v (mem_erase.mp hv).1)

variable [DecidableEq W]

/-- Merging several faces adds their degrees, including the two ends
of every edge that becomes a loop in the quotient. -/
theorem degree_map (ends : E → V × V) (A : Finset E) (f : V → W) (w : W) :
    degree (fun e => (f (ends e).1,f (ends e).2)) A w =
      ∑ v ∈ (vertices ends A).filter (fun v => f v = w), degree ends A v := by
  rw [degree_sum]
  exact sum_congr rfl fun e he => by
    simp only [mem_filter,(ends_mem ends he).1,(ends_mem ends he).2,true_and]

theorem map_even (ends : E → V × V) (A : Finset E) (f : V → W)
    (he : ∀ v, Even (degree ends A v)) (w : W) :
    Even (degree (fun e => (f (ends e).1,f (ends e).2)) A w) := by
  rw [degree_map]
  exact even_sum (degree ends A) fun v _ => he v

end Paper.RouteCycle
