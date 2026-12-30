import Paper.RotationTable

/-!
# Integer arithmetic expressions for preparing rotated gates

An explicit tree specifies the schedule for accumulation and rounding.
Its width predicate controls every intermediate result, including the
operands of each signed Euclidean division. The operation count charges
repeated subexpressions every time they occur.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open FinalLayer Paper.IntegerQuery Paper.GatePrecision

inductive Op where
  | add
  | sub
  | mul
  | quot

def Op.run : Op → ℤ → ℤ → ℤ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .quot => (· / ·)

inductive Expr where
  | word (a : ℤ)
  | bin (op : Op) (x y : Expr)

namespace Expr

def value : Expr → ℤ
  | .word a => a
  | .bin op x y => op.run x.value y.value

def ops : Expr → ℕ
  | .word _ => 0
  | .bin _ x y => x.ops + y.ops + 1

/-- All magnitudes are at most 2^w. Using w+1 bits for the magnitude
therefore also covers the upper endpoint. -/
def Bounded (w : ℕ) : Expr → Prop
  | .word a => a.natAbs ≤ 2^w
  | .bin op x y => x.Bounded w ∧ y.Bounded w ∧
      (op = .quot → 0 < y.value) ∧ (op.run x.value y.value).natAbs ≤ 2^w

variable {a b : ℕ} {x y : Expr}

theorem Bounded.size (hx : x.Bounded a) : x.value.natAbs ≤ 2^a := by
  cases x with
  | word _ => exact hx
  | bin _ _ _ => exact hx.2.2.2

theorem Bounded.mono (hx : x.Bounded a) (h : a ≤ b) : x.Bounded b := by
  have hpow : (2 : ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  induction x with
  | word t => exact (show t.natAbs ≤ 2^a from hx).trans hpow
  | bin op x y ix iy =>
    rw [Bounded] at hx ⊢
    exact ⟨ix hx.1, iy hx.2.1, hx.2.2.1, hx.2.2.2.trans hpow⟩

theorem Bounded.add (hx : x.Bounded a) (hy : y.Bounded a) :
    (bin .add x y).Bounded (a+1) := by
  rw [Bounded]
  refine ⟨hx.mono (by omega), hy.mono (by omega), by simp, ?_⟩
  rw [pow_succ, Nat.mul_two]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.size hy.size)

theorem Bounded.sub (hx : x.Bounded a) (hy : y.Bounded a) :
    (bin .sub x y).Bounded (a+1) := by
  rw [Bounded]
  refine ⟨hx.mono (by omega), hy.mono (by omega), by simp, ?_⟩
  rw [pow_succ, Nat.mul_two]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx.size hy.size)

theorem Bounded.mul (hx : x.Bounded a) (hy : y.Bounded b) :
    (bin .mul x y).Bounded (a+b) := by
  rw [Bounded]
  refine ⟨hx.mono (by omega), hy.mono (by omega), by simp, ?_⟩
  rw [Op.run, Int.natAbs_mul, pow_add]
  exact Nat.mul_le_mul hx.size hy.size

theorem Bounded.quot (hx : x.Bounded a) (hy : y.Bounded a) (hpos : 0 < y.value) :
    (bin .quot x y).Bounded a := by
  rw [Bounded]
  exact ⟨hx,hy,fun _ => hpos,(Int.natAbs_ediv_le_natAbs _ _).trans hx.size⟩

end Expr

/-- A complex pair of arithmetic expressions. -/
abbrev PairExpr := Expr × Expr

def PairExpr.value (x : PairExpr) : Pair := (x.1.value, x.2.value)

def PairExpr.Bounded (w : ℕ) (x : PairExpr) : Prop := x.1.Bounded w ∧ x.2.Bounded w

def literal (p : Pair) : PairExpr := (.word p.1, .word p.2)

def plus (p q : PairExpr) : PairExpr := (.bin .add p.1 q.1, .bin .add p.2 q.2)

def times (p q : PairExpr) : PairExpr :=
  (.bin .sub (.bin .mul p.1 q.1) (.bin .mul p.2 q.2),
   .bin .add (.bin .mul p.1 q.2) (.bin .mul p.2 q.1))

/-- Pairwise summation of the four tensor-product terms. -/
def four (f : EdgeSpace → PairExpr) : PairExpr :=
  plus (plus (f (0,0)) (f (0,1))) (plus (f (1,0)) (f (1,1)))

def rescale (r : ℕ) (x : Expr) : Expr :=
  let h : Expr := .word (2^(2*r+31))
  .bin .quot (.bin .add x h) (.bin .mul (.word 2) h)

def entryExpr (r : ℕ) (x y : SingleCode) (z : Code) (a b : EdgeSpace) : PairExpr :=
  let raw := four fun c =>
    times (times (literal (x a.1 c.1)) (literal (y a.2 c.2))) (literal (z c b))
  (rescale r raw.1, rescale r raw.2)

theorem four_value (f : EdgeSpace → PairExpr) :
    (four f).value = ∑ c, (f c).value := by
  rw [Fintype.sum_prod_type]
  simp only [Qubit, Fin.sum_univ_two]
  rfl

theorem rescale_value (r : ℕ) (x : Expr) :
    (rescale r x).value = nearest (2^(2*r+31)) x.value := rfl

/-- Evaluating the explicit arithmetic tree computes the same code as
the integer table builder. -/
theorem entryExpr_value (r : ℕ) (x y : SingleCode) (z : Code) (a b : EdgeSpace) :
    (entryExpr r x y z a b).value = rotate r x y z a b := by
  let f := fun c : EdgeSpace =>
    times (times (literal (x a.1 c.1)) (literal (y a.2 c.2))) (literal (z c b))
  change reduce r (four f).value = reduce r (numerator x y z a b)
  rw [four_value]
  rfl

/-- The arithmetic tree has 42 operations for each signed component. -/
theorem entryExpr_ops (r : ℕ) (x y : SingleCode) (z : Code) (a b : EdgeSpace) :
    (entryExpr r x y z a b).1.ops = 42 ∧ (entryExpr r x y z a b).2.ops = 42 :=
  ⟨rfl,rfl⟩

end Paper.RotationTable
