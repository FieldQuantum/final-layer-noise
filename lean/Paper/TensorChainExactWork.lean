import Paper.TensorChainContinuity

/-!
# Arithmetic cost before rounding

The complex evaluator emits a charged column from exact matrix entries,
with only strip rows included. It performs the same number of scalar
multiplications and additions as the Gaussian integer version. This is
a statement in the arithmetic model. Bit costs belong to the rounded
implementation.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Exact
open Finset FinalLayer Paper.Circuit Paper.Strip Paper.TensorCost
open Paper.FinitePrecision (joint)
noncomputable section

variable {L d : ℕ} (ls : Physical L d) (A : Finset (Site L))
  (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool)

/-- Use the two adjacent column words, omitting all wires outside the band. -/
def entry (j : ℕ) (a b : Fin (dim w d i)) : ℂ × ℕ :=
  let wires := if hj : j < L then
      chargedProd (List.ofFn fun r : Fin (height w d i) =>
        let row := stripRow w d i r
        (boundary ls A i x s (row, ⟨j,hj⟩) (readWire w d i a row), d+2))
    else (1, 0)
  let gates := chargedProd (List.ofFn fun t =>
    chargedProd ((slice (layout ls) j t).map fun g =>
      (readGate ls actual t g (adjacent w d i j a b g.1)
        (adjacent w d i j a b g.2.1), 1)))
  (wires.1 * gates.1, wires.2 + gates.2 + 1)

theorem entry_plain (hA : ∀ v ∈ insert i A, inside w d i v.1) :
    plain (entry ls A w i x s) = matrix ls actual A w i x s := by
  funext j a b
  by_cases hj : j < L
  · simp only [plain, entry, matrix, column, dif_pos hj, chargedProd_value, List.map_ofFn,
      List.prod_ofFn, Function.comp_def, List.map_map]
    congr 1
    refine prod_stripRow w d i (fun r => boundary ls A i x s (r,⟨j,hj⟩) (readWire w d i a r)) ?_
    intro r hr
    change boundary ls A i x s (r,⟨j,hj⟩) (readWire w d i a r) = 1
    rw [boundary, wire_omitted (layout ls) A w i x s (r,⟨j,hj⟩) a hA hr, map_one]
  · simp only [plain, entry, matrix, column, dif_neg hj, chargedProd_value, List.map_ofFn,
      List.prod_ofFn, Function.comp_def, List.map_map]

theorem entry_cost (j : ℕ) (a b : Fin (dim w d i)) :
    (entry ls A w i x s j a b).2 = (trimmed (layout ls) A w i x s j a b).2 := by
  by_cases hj : j < L <;>
    simp only [entry, trimmed, hj, dif_pos, dif_neg, chargedProd_cost, List.map_ofFn,
      List.length_map, List.length_ofFn, Function.comp_def, List.map_map, not_false_eq_true]

/-- The charged complex contraction, before discarding its zero imaginary part. -/
def sweep : ℂ × ℕ := chargedTransfer (entry ls A w i x s) L

theorem sweep_cost_eq :
    (sweep ls A w i x s).2 = (chargedTransfer (trimmed (layout ls) A w i x s) L).2 := by
  simp only [sweep, chargedTransfer_cost, entry_cost]

theorem sweep_spec (hA : ∀ v ∈ insert i A, inside w d i v.1)
    (hm : ∀ t, Matching (layout ls t))
    (hn : ∀ t, ∀ g ∈ layout ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ layout ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (sweep ls A w i x s).1 =
      (joint (bornProb (applyGateList (List.ofFn ls).flatten (ketZero (Site L)))) A i x s : ℂ) ∧
    (sweep ls A w i x s).2 ≤ (L+2) * dim w d i ^ 5 := by
  rw [sweep_cost_eq, sweep, chargedTransfer_value, entry_plain ls A w i x s hA]
  exact ⟨matrix_joint ls A i x s w hm hn hs,
    event_arithmetic (layout ls) A w i x s hm hs⟩

end
end Paper.TensorChain.Exact
