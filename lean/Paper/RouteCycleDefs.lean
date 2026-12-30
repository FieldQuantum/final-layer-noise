import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain

/-!
# Dual multigraphs in the path-side boundary argument

An edge is a label, with both ends specified by a map. Distinct labels
can have identical ends. A loop contributes two incidences at one vertex.
The vertex list of a walk records departures, excluding the last arrival.
-/
set_option autoImplicit false
namespace Paper.RouteCycle

variable {V E : Type*}

def Inc (ends : E → V × V) (e : E) (v : V) : Prop :=
  (ends e).1 = v ∨ (ends e).2 = v

def degree [DecidableEq V] (ends : E → V × V) (A : Finset E) (v : V) : ℕ :=
  ∑ e ∈ A, ((if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0))

def Step (ends : E → V × V) (e : E) (u v : V) : Prop :=
  ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u)

inductive Walk (ends : E → V × V) : V → List E → List V → V → Prop where
  | nil (u : V) : Walk ends u [] [] u
  | cons {e : E} {l : List E} {s : List V} {u v w : V} :
      Step ends e u v → Walk ends v l s w → Walk ends u (e :: l) (u :: s) w

def Simple [DecidableEq E] (ends : E → V × V) (C : Finset E) : Prop :=
  ∃ (u : V) (l : List E) (s : List V), Walk ends u l s u ∧
    l ≠ [] ∧ l.Nodup ∧ l.toFinset = C ∧ s.Nodup

end Paper.RouteCycle
