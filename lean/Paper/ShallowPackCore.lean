import Paper.AllToAllLaw

/-!
# Causal sets for an all-to-all schedule

Edges are stored in chronological order. To propagate a set of output wires
backwards, process the tail first. This construction is independent of gates.
-/

set_option autoImplicit false
namespace Paper.ShallowPack

open Finset Paper.AllToAll
noncomputable section

variable {V : Type} [LinearOrder V]

/-- Both inputs of a gate are possible ancestors of either output. -/
def step (e : V × V) (S : Finset V) : Finset V :=
  if e.1 ∈ S ∨ e.2 ∈ S then insert e.1 (insert e.2 S) else S

/-- Input wires which can affect the output wires S. -/
def backward : List (V × V) → Finset V → Finset V
  | [], S => S
  | e :: es, S => step e (backward es S)

theorem subset_step (e : V × V) (S : Finset V) : S ⊆ step e S := by
  unfold step
  split
  · exact fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)
  · exact Subset.rfl

theorem subset_backward (es : List (V × V)) (S : Finset V) : S ⊆ backward es S := by
  induction es with
  | nil => exact Subset.rfl
  | cons e es ih => exact ih.trans (subset_step _ _)

theorem backward_append (es fs : List (V × V)) (S : Finset V) :
    backward (es ++ fs) S = backward es (backward fs S) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.cons_append, backward, backward, ih]

theorem step_mono (e : V × V) {S T : Finset V} (h : S ⊆ T) : step e S ⊆ step e T := by
  unfold step
  split
  next hs =>
    rw [if_pos (hs.imp (@h _) (@h _))]
    exact insert_subset_insert _ (insert_subset_insert _ h)
  next =>
    exact h.trans (subset_step _ _)

theorem backward_mono (es : List (V × V)) {S T : Finset V} (h : S ⊆ T) :
    backward es S ⊆ backward es T := by
  induction es with
  | nil => exact h
  | cons e es ih => exact step_mono _ ih

variable [Fintype V] {d : ℕ}

/-- Backward input cone of a single output wire. -/
def C (σ : Schedule V d) (x : V) : Finset V := backward (edges σ) {x}

theorem self_mem_C (σ : Schedule V d) (x : V) : x ∈ C σ x :=
  subset_backward (edges σ) {x} (mem_singleton_self x)

end
end Paper.ShallowPack
