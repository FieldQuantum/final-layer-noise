import Paper.OracleInputBuild

/-! Charged physical selection, table assembly, and context lookup. -/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds

variable {L d r : ℕ}

/-!
Charges count word operations on finite arrays and lists in the same model
as the column evaluator. A membership test may scan the entire set. In a
layer with m gates and a context of size a, two such scans per gate and
one distance scan for every grid site require at most
64 (a+1) (m+L²+1) operations, including iteration and output writes.
-/

def selectPass (A : Finset (Site L)) : Table L → Table L × ℕ
  | [] => ([], 1)
  | layer :: rest =>
    let keep := layer.filter fun g => decide (g.1 ∈ A ∨ g.2.1 ∈ A)
    let p := selectPass (ball A 1) rest
    (keep :: p.1, p.2 + 64*(A.card+1)*(layer.length+L*L+1))

theorem selectPass_eq (A : Finset (Site L)) (ls : Table L) :
    (selectPass A ls).1 = select A ls := by
  induction ls generalizing A with
  | nil => rfl
  | cons l ls ih => simp only [selectPass, select, ih]

theorem selectPass_cost (A : Finset (Site L)) (ls : Table L) :
    (selectPass A ls).2 ≤ 1 + 64*(L*L+1)*(ls.flatten.length + ls.length*(L*L+1)) := by
  induction ls generalizing A with
  | nil => simp [selectPass]
  | cons l ls ih =>
    have ha : A.card ≤ L * L := by simpa [Site] using card_le_univ A
    simp only [selectPass, List.flatten_cons, List.length_append, List.length_cons]
    refine (Nat.add_le_add (ih (ball A 1)) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 64 (Nat.add_le_add_right ha 1)))).trans ?_
    exact le_of_eq (by ring)

/-- Produce the conditioning set as well as the selected layers. The same
pair serves both output signs. Charge a complete context scan, insertion,
and both list reversals in addition to the backward pass. -/
def prepare (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (Finset (Site L) × Table L) × ℕ :=
  let A := context T w i
  let p := selectPass (insert i A) ls.reverse
  ((A, p.1.reverse), p.2 + 64*(L*L + ls.length + 1))

theorem prepare_eq (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (prepare ls T w i).1 = (context T w i, cone ls (context T w i) i) := by
  simp only [prepare, selectPass_eq, cone]

def selectionBudget (L d : ℕ) :=
  1 + 64*(L*L+1)*(d*(L*L) + d*(L*L+1)) + 64*(L*L + d + 1)

theorem prepare_cost {U : Gates L d} {ls : Table L} (h : Accurate U r ls)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (prepare ls T w i).2 ≤ selectionBudget L d := by
  have hl : ls.reverse.flatten.length = ls.flatten.length := by
    simp only [List.length_flatten, List.map_reverse, List.sum_reverse]
  simp only [prepare, selectionBudget, table_length h]
  apply Nat.add_le_add_right
  apply (selectPass_cost _ _).trans
  rw [hl, List.length_reverse, table_length h]
  gcongr
  exact table_count h

/-- The cache is indexed first by occurrence and then by the row and
column of the four-dimensional matrix. -/
abbrev Cache (L d : ℕ) :=
  _root_.Vector (_root_.Vector (_root_.Vector Pair 4) 4) (circuitEdges L d).length

def cache (z : Input L d) : Cache L d :=
  _root_.Vector.ofFn fun k => _root_.Vector.ofFn fun a : Fin 4 =>
    _root_.Vector.ofFn fun b : Fin 4 =>
      z k (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

def fetch (c : Cache L d) : Input L d := fun k a b =>
  c[k.val][(finProdFinEquiv a).val][(finProdFinEquiv b).val]

theorem fetch_cache (z : Input L d) : fetch (cache z) = z := by
  funext k a b
  simp [fetch, cache]

def assemble : List (List (Site L × Site L)) → List Code → Table L × ℕ
  | [], _ => ([], 1)
  | l :: ls, z =>
    let e := l.zipWith (fun p c => (p.1, p.2, c)) (z.take l.length)
    let p := assemble ls (z.drop l.length)
    (e :: p.1, p.2 + 32*(l.length+1))

theorem assemble_eq (es : List (List (Site L × Site L))) (z : List Code) :
    (assemble es z).1 = attachCodes es z := by
  induction es generalizing z with
  | nil => rfl
  | cons l es ih => simp only [assemble, attachCodes, ih]

theorem assemble_cost (es : List (List (Site L × Site L))) (z : List Code) :
    (assemble es z).2 = 1 + 32*(es.flatten.length + es.length) := by
  induction es generalizing z with
  | nil => simp [assemble]
  | cons l es ih =>
    simp only [assemble, ih, List.flatten_cons, List.length_append, List.length_cons]
    ring

/-- Fill the matrix cache, enumerate all layer addresses and zip the two
streams. The oracle's internal time is charged separately. Each stored
matrix uses 16 complex requests. Two complete generations of the schedule
are paid for, including its use to determine the number of requests. -/
def stage (z : Input L d) : Table L × ℕ :=
  let c := cache z
  let p := assemble (layout L d) ((List.finRange (circuitEdges L d).length).map (fetch c))
  (p.1, p.2 + 256 * ((L*L + 1)*(d+1) + (circuitEdges L d).length))

theorem stage_eq (z : Input L d) : (stage z).1 = build z := by
  simp only [stage, fetch_cache, assemble_eq, build]

def stageBudget (L d : ℕ) :=
  1 + 32*(d*(L*L) + d) + 256*((L*L + 1)*(d+1) + d*(L*L))

theorem stage_cost (z : Input L d) : (stage z).2 ≤ stageBudget L d := by
  simp only [stage, stageBudget, assemble_cost, layout_flatten, layout_length]
  gcongr <;> exact gate_count L d

theorem stage_accurate {U : Gates L d} {z : Input L d} (h : Answers U r z) :
    Accurate U r (stage z).1 := by rw [stage_eq]; exact build_accurate h

end Paper.OracleInput
