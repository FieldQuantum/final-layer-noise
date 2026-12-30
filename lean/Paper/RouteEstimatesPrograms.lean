import Paper.RouteEstimatesProjection
import Paper.RouteEstimatesLayers

/-!
# SM S9. Patch states in the joint likelihood calculation

We run three disjoint patch programs with the same prefix convention
as in the linear XEB calculation. The physical patch state used in
the likelihood ratio is exactly the one used in that calculation.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Distance

open Paper.Empirical.Patch Paper.RouteEstimates.Sycamore
noncomputable section

variable {V : Fin 3 → Type} [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)]

def tag (r : Fin 3) (gs : List (Local (V r))) : List (Instruction V) :=
  gs.map (Sigma.mk r)

omit [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] in
private theorem tag_same (r : Fin 3) (gs : List (Local (V r))) :
    (tag (V := V) r gs).filterMap (restrict r) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change ((Sigma.mk r g) :: tag (V := V) r gs).filterMap (restrict r) = _
    rw [List.filterMap_cons,ih]
    simp [restrict]

omit [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] in
private theorem tag_other {r s : Fin 3} (h : r ≠ s) (gs : List (Local (V r))) :
    (tag (V := V) r gs).filterMap (restrict s) = [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change ((Sigma.mk r g) :: tag (V := V) r gs).filterMap (restrict s) = _
    rw [List.filterMap_cons,ih]
    simp [restrict,h]

variable {I : Fin 3 → Type} [∀ r, DecidableEq (I r)] [∀ r, Fintype (I r)]
  {A : ∀ r, I r → Type} {layer : ∀ r, I r → Fin 81}

def cuts (layer : ∀ r, I r → Fin 81) (d : Fin 41) (r : Fin 3) := through (layer r) d

def programs (G : ∀ r, Schedule (A r) (layer r) (V r))
    (d : Fin 41) (x : ∀ r, Start A (cuts layer d) r) : List (Instruction V) :=
  tag 0 (layers (G 0) d (x 0)).flatten ++ tag 1 (layers (G 1) d (x 1)).flatten ++
    tag 2 (layers (G 2) d (x 2)).flatten

omit [∀ r, DecidableEq (I r)] in
theorem patch_programs (G : ∀ r, Schedule (A r) (layer r) (V r))
    (d : Fin 41) (x : ∀ r, Start A (cuts layer d) r) (r : Fin 3) :
    patchState (programs G d x) r = state (G r) d (x r) := by
  have h (i j : Fin 3) (gs : List (Local (V i))) (hij : i ≠ j) :=
    tag_other (V := V) hij gs
  fin_cases r <;>
    simp [programs,patchState,List.filterMap_append,tag_same,
      h 0 1 _ (by decide),h 0 2 _ (by decide),h 1 0 _ (by decide),
      h 1 2 _ (by decide),h 2 0 _ (by decide),h 2 1 _ (by decide),state]

end
end Paper.RouteEstimates.Distance
