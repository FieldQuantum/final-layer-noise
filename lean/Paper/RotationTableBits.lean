import Paper.RotationTableMachine

/-!
# Bit cost of the rotated gate table on a fixed layout

This accounts for the suffix scans, all signed arithmetic, intermediate
word lengths and reading each signed literal, starting with the indexed
gate and single-qubit oracle replies. The gate layout is an input to the
procedure. The same procedure handles arbitrary orders of the matchings.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.GatePrecision
open Paper.FinitePrecision Paper.OracleInput

variable {L d r : ℕ}

/-- Evaluated table indexed by occurrence, with no real-valued operations. -/
def bitTable (r : ℕ) (es : List (Site L × Site L))
    (w : Site L → SingleCode) (z : Fin es.length → Code) : Fin es.length → Code :=
  fun k a b => (evaluate r es w z k a b).1

def bitCost (r : ℕ) (es : List (Site L × Site L))
    (w : Site L → SingleCode) (z : Fin es.length → Code) : ℕ :=
  ∑ k, ∑ a, ∑ b, (evaluate r es w z k a b).2

def bitBudget (r L m : ℕ) : ℕ :=
  m * 16 * (170 * unitCost (3*r+42) + 2*((32*L+9)*m+1))

/-- Ideal integer-arithmetic value on the same edge schedule. -/
def layoutCode (r : ℕ) (es : List (Site L × Site L))
    (htouch : ∀ v, (touchingIndices es v).Nonempty)
    (w : Site L → SingleCode) (z : Fin es.length → Code) (k : Fin es.length) : Code :=
  let e := es.get k
  rotate r
    (if lastGate es e.1 (htouch e.1) = k then w e.1 else identityCode (r+10))
    (if lastGate es e.2 (htouch e.2) = k then w e.2 else identityCode (r+10))
    (z k)

variable {es : List (Site L × Site L)} {w : Site L → SingleCode} {z : Fin es.length → Code}
  {W : Site L → Gate Qubit} {U : Fin es.length → Gate EdgeSpace}

private theorem selected {A : Gate Qubit} {x : SingleCode} (h : SingleClose r A x)
    (P : Prop) [Decidable P] :
    SingleClose r (if P then A else 1) (if P then x else identityCode r) := by
  by_cases hP : P
  · simpa only [if_pos hP] using h
  · simpa only [if_neg hP] using identity_close r

theorem evaluate_spec (htouch : ∀ v, (touchingIndices es v).Nonempty)
    (hU : ∀ k, Close (r+10) (U k) (z k)) (hW : ∀ v, SingleClose (r+10) (W v) (w v))
    (k : Fin es.length) (a b : EdgeSpace) :
    (evaluate r es w z k a b).1 = layoutCode r es htouch w z k a b ∧
    (evaluate r es w z k a b).2 ≤
      170 * unitCost (3*r+42) + 2*((32*L+9)*es.length+1) := by
  let e := es.get k
  have h := execute_entry (selected (hW e.1) (lastGate es e.1 (htouch e.1) = k))
    (selected (hW e.2) (lastGate es e.2 (htouch e.2) = k)) (hU k) a b
  simp only [evaluate, flags_spec es htouch, decide_eq_true_eq]
  refine ⟨h.1, Nat.add_le_add h.2 ?_⟩
  rw [flags_cost]
  gcongr
  exact Nat.sub_le _ _

theorem bitTable_eq (htouch : ∀ v, (touchingIndices es v).Nonempty)
    (hU : ∀ k, Close (r+10) (U k) (z k)) (hW : ∀ v, SingleClose (r+10) (W v) (w v)) :
    bitTable r es w z = layoutCode r es htouch w z :=
  funext fun k => funext fun a => funext fun b => (evaluate_spec htouch hU hW k a b).1

theorem bitTable_close (htouch : ∀ v, (touchingIndices es v).Nonempty)
    (hU : ∀ k, Close (r+10) (U k) (z k)) (hW : ∀ v, SingleClose (r+10) (W v) (w v))
    (k : Fin es.length) :
    Close r (absorbFactor es htouch W k * U k) (bitTable r es w z k) := by
  rw [bitTable_eq htouch hU hW]
  let e := es.get k
  exact rotate_close (selected (hW e.1) (lastGate es e.1 (htouch e.1) = k))
    (selected (hW e.2) (lastGate es e.2 (htouch e.2) = k)) (hU k)

theorem bitCost_le (htouch : ∀ v, (touchingIndices es v).Nonempty)
    (hU : ∀ k, Close (r+10) (U k) (z k)) (hW : ∀ v, SingleClose (r+10) (W v) (w v))
    {m : ℕ} (hm : es.length ≤ m) :
    bitCost r es w z ≤ bitBudget r L m := by
  have h := sum_le_sum (s := univ) (fun k _ => sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) (fun b _ => (evaluate_spec htouch hU hW k a b).2)))
  apply h.trans
  simp only [sum_const, card_univ, smul_eq_mul, EdgeSpace, Qubit, Fintype.card_prod,
    Fintype.card_fin]
  rw [bitBudget, ← mul_assoc, ← mul_assoc, mul_assoc es.length]
  gcongr

/-- The original matching schedule, ready for the existing integer sampler.
The indexed input conversion and suffix comparisons are both included. -/
theorem prepared_budget (hL : 2 ≤ L) (hd : 2 ≤ d)
    {V : Gates L d} {x : Input L d}
    (hU : Answers V (r+10) x) (hW : ∀ v, SingleClose (r+10) (W v) (w v)) :
    let htouch := circuitEdges_touching_nonempty hL hd
    let table := bitTable r (circuitEdges L d) w x
    Accurate (fun k => absorbFactor (circuitEdges L d) htouch W k * V k)
      r (build table) ∧
    bitCost r (circuitEdges L d) w x ≤ bitBudget r L (d*(L*L)) := by
  intro htouch table
  exact ⟨OracleInput.build_accurate (bitTable_close htouch hU hW),
    bitCost_le htouch hU hW (gate_count L d)⟩

end Paper.RotationTable
