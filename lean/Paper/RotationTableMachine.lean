import Paper.RotationTableFlags
import Paper.TensorCostSigned
import Paper.IntegerSearch

/-!
# Counted evaluator for the rotation arithmetic

The layout and loop bounds are fixed. We count the flag comparisons per
entry, signed bit arithmetic and a word read per literal. The read charge
includes selecting a signed input or a known identity/rounding constant.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.GatePrecision
open Paper.FinitePrecision Paper.OracleInput
open Paper.TensorCost.Bit

def unitCost (s : ℕ) := 4096*(s+1)^2

def Op.execute : Op → ℕ → ℤ → ℤ → ℤ × ℕ
  | .add => iadd
  | .sub => isub
  | .mul => imul
  | .quot => ediv

theorem Op.execute_spec (op : Op) {s : ℕ} {x y : ℤ}
    (hx : x.natAbs < 2^s) (hy : y.natAbs < 2^s) (hpos : op = .quot → 0 < y) :
    (op.execute s x y).1 = op.run x y ∧ (op.execute s x y).2 ≤ unitCost s := by
  have h : 256*(s+1)^2 ≤ unitCost s := Nat.mul_le_mul_right _ (by decide)
  cases op with
  | add => exact ⟨(iadd_spec hx hy).1, (iadd_spec hx hy).2.trans h⟩
  | sub => exact ⟨(isub_spec hx hy).1, (isub_spec hx hy).2.trans h⟩
  | mul => exact ⟨(imul_spec hx hy).1, (imul_spec hx hy).2.trans h⟩
  | quot => exact ediv_spec hx hy (hpos rfl)

/-- Words are read at full width, including one sign bit. Arithmetic
counters have no influence on the returned integer. -/
def Expr.execute (s : ℕ) : Expr → ℤ × ℕ
  | .word a => (a, 8*(s+1))
  | .bin op l r =>
    let x := l.execute s
    let y := r.execute s
    let z := op.execute s x.1 y.1
    (z.1, x.2 + y.2 + z.2)

variable {u s : ℕ}

theorem Expr.Bounded.execute_spec {e : Expr} (he : e.Bounded u) (hs : u < s) :
    (e.execute s).1 = e.value ∧ (e.execute s).2 ≤ (2*e.ops+1) * unitCost s := by
  induction e with
  | word t =>
    refine ⟨rfl, ?_⟩
    simp only [execute, ops, mul_zero, zero_add, one_mul, unitCost]
    nlinarith
  | bin op l r il ir =>
    rw [Bounded] at he
    obtain ⟨hl,hr,hpos,_⟩ := he
    obtain ⟨hlv,hlc⟩ := il hl
    obtain ⟨hrv,hrc⟩ := ir hr
    have hp : (2 : ℕ)^u < 2^s := Nat.pow_lt_pow_right (by decide) hs
    obtain ⟨hv,hc⟩ := op.execute_spec (hl.size.trans_lt hp) (hr.size.trans_lt hp) hpos
    rw [execute, value, ops]
    simp only [hlv, hrv, hv, true_and]
    exact (Nat.add_le_add (Nat.add_le_add hlc hrc) hc).trans_eq (by ring)

/-- A complex component pair, evaluated by its two signed trees. -/
def PairExpr.execute (s : ℕ) (e : PairExpr) : Pair × ℕ :=
  let a := e.1.execute s
  let b := e.2.execute s
  ((a.1,b.1), a.2 + b.2)

theorem PairExpr.Bounded.execute_spec {e : PairExpr} (he : e.Bounded u) (hs : u < s) :
    (e.execute s).1 = e.value ∧
    (e.execute s).2 ≤ ((2*e.1.ops+1) + (2*e.2.ops+1)) * unitCost s := by
  obtain ⟨hx,cx⟩ := he.1.execute_spec hs
  obtain ⟨hy,cy⟩ := he.2.execute_spec hs
  rw [add_mul]
  exact ⟨Prod.ext hx hy, Nat.add_le_add cx cy⟩

variable {L r : ℕ}

/-- Count a separate layout scan for each matrix entry. This deliberately
allows recomputation of the same two flags at different entries. -/
def evaluate (r : ℕ) (es : List (Site L × Site L))
    (w : Site L → SingleCode) (z : Fin es.length → Code)
    (k : Fin es.length) (a b : EdgeSpace) : Pair × ℕ :=
  let f := flags es k
  let e := es.get k
  let x := if f.1.1 then w e.1 else identityCode (r+10)
  let y := if f.1.2 then w e.2 else identityCode (r+10)
  let t := (entryExpr r x y (z k) a b).execute (3*r+42)
  (t.1, t.2 + f.2)

theorem execute_entry {A B : Gate Qubit} {U : Gate EdgeSpace}
    {x y : SingleCode} {z : Code}
    (hx : SingleClose (r+10) A x) (hy : SingleClose (r+10) B y)
    (hz : Close (r+10) U z) (a b : EdgeSpace) :
    ((entryExpr r x y z a b).execute (3*r+42)).1 = rotate r x y z a b ∧
    ((entryExpr r x y z a b).execute (3*r+42)).2 ≤ 170 * unitCost (3*r+42) := by
  have h := (entryExpr_bounded hx hy hz a b).execute_spec (s := 3*r+42) (by omega)
  obtain ⟨hr,hi⟩ := entryExpr_ops r x y z a b
  rw [hr,hi,entryExpr_value] at h
  exact h

end Paper.RotationTable
