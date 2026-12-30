import Paper.RouteDualParity
import Paper.RouteBondWalk
import Paper.RouteCycle

/-!
# SM 1366. Finite crossing parity along primal walks

A finite parity calculation locates a selected edge in every primal
walk between the ends of a crossing. The continuous argument below
will also establish separation for paths in the entire plane.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset Edge} {x y : Point}

theorem cycle_parity (h : Simple (ends n V) C) (q : Face) :
    Even (degree (ends n V) C q) := by
  rcases h.degree_cases q with he|he <;> rw [he] <;> decide

/-- Every primal walk across a selected dual edge has a consecutive
pair crossing the dual cycle. This is the finite separation step. -/
theorem cycle_separates (hv : V ⊆ grid n) (hC : C ⊆ cut n V)
    (h : Simple (ends n V) C) (he : (x,y) ∈ C) {l : List Point}
    (hi : ∀ z ∈ x :: l, z ∈ grid n) (hw : List.Chain' (augmented V) (x :: l))
    (hl : (x :: l).getLast? = some y) :
    ∃ s u v t, x :: l = s ++ u :: v :: t ∧ ((u,v) ∈ C ∨ (v,u) ∈ C) :=
  crossing_in_walk hv hC (selected_squares hv hC (cycle_parity h))
    (selected_triangles hv hC (cycle_parity h)) he hi hw hl

end
end Paper.RouteDual
