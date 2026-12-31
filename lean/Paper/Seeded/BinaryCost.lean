import Mathlib.Data.Nat.Bits
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary arithmetic for the column sampler

The machine values are sign and magnitude, least significant bit first.
High zero padding and either sign of zero are allowed. Each pass reads
and advances bit streams, computes Boolean gates and writes output bits.
The cost model counts these operations, with a fixed allowance for loop
control. A selector can choose a stream without copying it. Loop lengths
are public and may be unrolled. Charges are annotations, not work done
by the simulated machine. Conversion to and from ℤ in the interface gives
the mathematical semantics of bit strings.

In particular, the multiplication routine uses one shift and one ripple
addition per multiplier bit. None of the bit routines uses an unbounded
integer addition, multiplication, or comparison on a data operand.
-/

set_option autoImplicit false
namespace Paper.Seeded.BinaryCost

structure Run (α : Type) where
  val : α
  ops : ℕ

abbrev Bits := List Bool

/-- Mathematical value of a magnitude, independent of high zero padding. -/
def value : Bits → ℕ
  | [] => 0
  | b :: xs => Nat.bit b (value xs)

theorem value_bits (x : ℕ) : value x.bits = x := by
  induction x using Nat.binaryRec' with
  | z => simp [value]
  | f b x h ih =>
    rw [Nat.bits_append_bit x b h, value, ih]

theorem value_split (xs : Bits) : value xs = xs.headI.toNat + 2 * value xs.tail := by
  cases xs with
  | nil => rfl
  | cons b xs => exact (Nat.bit_val b (value xs)).trans (Nat.add_comm _ _)

theorem tail_lt {xs : Bits} {k : ℕ} (h : value xs < 2^(k+1)) :
    value xs.tail < 2^k := by
  rw [pow_succ, value_split] at h
  omega

private def carry (x y c : Bool) := (x && y) || (c && (x ^^ y))

private def borrow (x y c : Bool) := (!x && y) || (c && !(x ^^ y))

private lemma carry_spec (x y c : Bool) :
    (x ^^ y ^^ c).toNat + 2 * (carry x y c).toNat = x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

private lemma borrow_spec (x y c : Bool) :
    (x ^^ y ^^ c).toNat + y.toNat + c.toNat = x.toNat + 2 * (borrow x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- Per digit, four stream operations, at most eight Boolean gates and
four units for writing and control. Retain the high carry bit. -/
def plus : ℕ → Bits → Bits → Bool → Run Bits
  | 0, _, _, c => ⟨[c], 1⟩
  | k+1, x, y, c =>
    let a := x.headI
    let b := y.headI
    let t := plus k x.tail y.tail (carry a b c)
    ⟨(a ^^ b ^^ c) :: t.val, t.ops + 16⟩

/-- Ripple subtraction returns the low digits and the final borrow. -/
def minus : ℕ → Bits → Bits → Bool → Run (Bits × Bool)
  | 0, _, _, c => ⟨([], c), 1⟩
  | k+1, x, y, c =>
    let a := x.headI
    let b := y.headI
    let t := minus k x.tail y.tail (borrow a b c)
    ⟨((a ^^ b ^^ c) :: t.val.1, t.val.2), t.ops + 16⟩

theorem plus_ops (k : ℕ) (x y : Bits) (c : Bool) :
    (plus k x y c).ops = 16*k + 1 := by
  induction k generalizing x y c with
  | zero => rfl
  | succ k ih => simp only [plus, ih]; omega

theorem minus_ops (k : ℕ) (x y : Bits) (c : Bool) :
    (minus k x y c).ops = 16*k + 1 := by
  induction k generalizing x y c with
  | zero => rfl
  | succ k ih => simp only [minus, ih]; omega

theorem plus_spec {k : ℕ} {x y : Bits} (hx : value x < 2^k) (hy : value y < 2^k) (c : Bool) :
    value (plus k x y c).val = value x + value y + c.toNat := by
  induction k generalizing x y c with
  | zero =>
    simp only [plus, value, Nat.bit_val, pow_zero] at *
    omega
  | succ k ih =>
    simp only [plus, value, Nat.bit_val]
    rw [ih (tail_lt hx) (tail_lt hy)]
    have := carry_spec x.headI y.headI c
    have := value_split x
    have := value_split y
    omega

theorem minus_spec {k : ℕ} {x y : Bits} (hx : value x < 2^k) (hy : value y < 2^k) (c : Bool) :
    let t := (minus k x y c).val
    value t.1 < 2^k ∧ value t.1 + value y + c.toNat = value x + 2^k * t.2.toNat := by
  induction k generalizing x y c with
  | zero =>
    simp only [minus, value, pow_zero, one_mul] at *
    omega
  | succ k ih =>
    obtain ⟨hl, he⟩ := ih (tail_lt hx) (tail_lt hy) (borrow x.headI y.headI c)
    simp only [minus, value, Nat.bit_val, pow_succ, Nat.mul_right_comm (2^k) 2]
    have := borrow_spec x.headI y.headI c
    have := Bool.toNat_le (x.headI ^^ y.headI ^^ c)
    have := value_split x
    have := value_split y
    omega

/-- One multiplier digit per round, selecting zero or x. The previous
product is shifted by prepending false. The adder uses k+n+1 bits. -/
def times (k : ℕ) : ℕ → Bits → Bits → Run Bits
  | 0, _, _ => ⟨[], 1⟩
  | n+1, x, y =>
    let t := times k n x y.tail
    let a := plus (k+n+1) (false :: t.val) (if y.headI then x else []) false
    ⟨a.val, t.ops + a.ops + 6⟩

theorem times_ops (k n : ℕ) (x y : Bits) :
    (times k n x y).ops ≤ 24*(k+n+1)*n + 1 := by
  induction n generalizing y with
  | zero => simp [times]
  | succ n ih =>
    simp only [times, plus_ops]
    nlinarith [ih y.tail]

theorem times_spec {k n : ℕ} {x y : Bits} (hx : value x < 2^k) (hy : value y < 2^n) :
    value (times k n x y).val = value x * value y := by
  induction n generalizing y with
  | zero =>
    have hy' : value y = 0 := by rw [pow_zero] at hy; omega
    rw [hy', Nat.mul_zero]
    rfl
  | succ n ih =>
    have hy' := tail_lt hy
    have hp : value (false :: (times k n x y.tail).val) < 2^(k+n+1) := by
      rw [value, Nat.bit_val, ih hy', pow_succ, pow_add]
      have := Nat.mul_lt_mul_of_lt_of_le hx hy'.le (Nat.two_pow_pos n)
      simp only [Bool.toNat_false, Nat.add_zero]
      omega
    have hq : value (if y.headI then x else []) < 2^(k+n+1) := by
      split
      · exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.two_pow_pos _
    simp only [times]
    rw [plus_spec hp hq, value, Nat.bit_val, ih hy', value_split y]
    cases y.headI <;> simp [value] <;> ring

/-- Signed magnitude, with no normalization needed after an arithmetic operation. -/
structure Signed where
  neg : Bool
  mag : Bits

def Signed.denote (x : Signed) : ℤ :=
  if x.neg then -(value x.mag : ℤ) else (value x.mag : ℤ)

def Signed.flip (x : Signed) : Signed := ⟨!x.neg, x.mag⟩

theorem Signed.flip_denote (x : Signed) : x.flip.denote = -x.denote := by
  unfold Signed.denote Signed.flip
  cases x.neg <;> simp

/-- Both subtractions are charged. The first borrow selects the
nonnegative magnitude and the sign. -/
def difference (k : ℕ) (x y : Bits) : Run Signed :=
  let a := minus k x y false
  let b := minus k y x false
  ⟨⟨a.val.2, if a.val.2 then b.val.1 else a.val.1⟩, a.ops + b.ops + 3⟩

theorem difference_spec {k : ℕ} {x y : Bits} (hx : value x < 2^k) (hy : value y < 2^k) :
    (difference k x y).val.denote = (value x : ℤ) - value y := by
  obtain ⟨h₁, h₂⟩ := minus_spec hx hy false
  obtain ⟨h₃, h₄⟩ := minus_spec hy hx false
  cases ha : (minus k x y false).val.2 <;> cases hb : (minus k y x false).val.2 <;>
    simp [difference, Signed.denote, ha, hb] at * <;> omega

/-- Select between ordinary addition and a signed difference. -/
def combine (k : ℕ) (x y : Signed) : Run Signed :=
  let a := plus k x.mag y.mag false
  let b := difference k x.mag y.mag
  let z := if x.neg = y.neg then ⟨x.neg,a.val⟩ else if x.neg then b.val.flip else b.val
  ⟨z, a.ops + b.ops + 5⟩

theorem combine_spec {k : ℕ} {x y : Signed} (hx : value x.mag < 2^k) (hy : value y.mag < 2^k) :
    (combine k x y).val.denote = x.denote + y.denote := by
  have hs := difference_spec hx hy
  have hp := plus_spec hx hy false
  cases h : x.neg <;> cases h' : y.neg <;>
    simp only [combine, h, h', Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Signed.flip_denote, hs] <;>
    simp [Signed.denote, h, h', hp] <;> omega

theorem combine_ops (k : ℕ) (x y : Signed) : (combine k x y).ops = 48*k+11 := by
  simp only [combine, difference, minus_ops, plus_ops]
  omega

theorem combine_length (k : ℕ) (x y : Signed) : (combine k x y).val.mag.length ≤ k+1 := by
  have ha (n : ℕ) (a b : Bits) (c : Bool) : (plus n a b c).val.length = n+1 := by
    induction n generalizing a b c <;> simp_all only [plus, List.length_cons, List.length_nil]
  have hb (n : ℕ) (a b : Bits) (c : Bool) : (minus n a b c).val.1.length = n := by
    induction n generalizing a b c <;> simp_all only [minus, List.length_cons, List.length_nil]
  unfold combine
  simp only [difference, Signed.flip]
  split_ifs <;> simp [ha, hb]

def product (k : ℕ) (x y : Signed) : Run Signed :=
  let a := times k k x.mag y.mag
  ⟨⟨x.neg ^^ y.neg, a.val⟩, a.ops + 3⟩

theorem product_spec {k : ℕ} {x y : Signed} (hx : value x.mag < 2^k) (hy : value y.mag < 2^k) :
    (product k x y).val.denote = x.denote * y.denote := by
  have hm := times_spec hx hy
  unfold product Signed.denote
  cases x.neg <;> cases y.neg <;> simp [hm]

/-- The zero test also handles negative zero and padded results. -/
def nonzero : Bits → Run Bool
  | [] => ⟨false, 1⟩
  | b :: xs =>
    let t := nonzero xs
    ⟨b || t.val, t.ops + 4⟩

theorem nonzero_ops (x : Bits) : (nonzero x).ops = 4*x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp only [nonzero, List.length_cons, ih]; omega

theorem nonzero_spec (x : Bits) : (nonzero x).val = true ↔ 0 < value x := by
  induction x with
  | nil => simp [nonzero, value]
  | cons b xs ih =>
    simp only [nonzero, Bool.or_eq_true, ih, value, Nat.bit_val]
    cases b <;> simp

def less (k : ℕ) (x y : Signed) : Run Bool :=
  let d := combine k x y.flip
  let z := nonzero d.val.mag
  ⟨d.val.neg && z.val, d.ops + z.ops + 3⟩

theorem less_spec {k : ℕ} {x y : Signed} (hx : value x.mag < 2^k) (hy : value y.mag < 2^k) :
    (less k x y).val = decide (x.denote < y.denote) := by
  have hd := combine_spec (x := x) (y := y.flip) hx hy
  rw [Signed.flip_denote] at hd
  apply Bool.eq_iff_iff.mpr
  simp only [less, Bool.and_eq_true, nonzero_spec, decide_eq_true_eq]
  generalize combine k x y.flip = d at *
  unfold Signed.denote at *
  cases h : d.val.neg <;> simp [h] at * <;> omega

/-- There are k+1 magnitude digits, including the endpoint 2^k. -/
def budget (k : ℕ) := 100 * (k+2)^2

/-- These bounds do not require canonical representations. The preceding
pass may have left high zero padding or a sign on a zero magnitude. -/
theorem signed_cost (k : ℕ) (x y : Signed) :
    (combine (k+1) x y).ops ≤ budget k ∧
    (combine (k+1) x y.flip).ops + 1 ≤ budget k ∧
    (product (k+1) x y).ops ≤ budget k ∧
    (less (k+1) x y).ops ≤ budget k := by
  simp only [product, less, combine_ops, nonzero_ops, budget]
  have ht := times_ops (k+1) (k+1) x.mag y.mag
  have hl := combine_length (k+1) x y.flip
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Canonical representative. The bit procedures also work on any other
representative by 'combine_spec', 'product_spec' and 'less_spec'. -/
def reprInt (x : ℤ) : Signed := ⟨decide (x < 0), x.natAbs.bits⟩

@[simp] theorem reprInt_denote (x : ℤ) : (reprInt x).denote = x := by
  simp only [reprInt, Signed.denote, value_bits, decide_eq_true_eq]
  split <;> omega

theorem mag_lt {k : ℕ} {x : ℤ} (h : x.natAbs ≤ 2^k) :
    value (reprInt x).mag < 2^(k+1) := by
  simp only [reprInt, value_bits]
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

def add (k : ℕ) (x y : ℤ) : Run ℤ :=
  let r := combine (k+1) (reprInt x) (reprInt y)
  ⟨r.val.denote, r.ops⟩

def sub (k : ℕ) (x y : ℤ) : Run ℤ :=
  let r := combine (k+1) (reprInt x) (reprInt y).flip
  ⟨r.val.denote, r.ops+1⟩

def mul (k : ℕ) (x y : ℤ) : Run ℤ :=
  let r := product (k+1) (reprInt x) (reprInt y)
  ⟨r.val.denote, r.ops⟩

def lt (k : ℕ) (x y : ℤ) : Run Bool :=
  less (k+1) (reprInt x) (reprInt y)

variable {k : ℕ} {x y : ℤ}

theorem add_spec (hx : x.natAbs ≤ 2^k) (hy : y.natAbs ≤ 2^k) :
    (add k x y).val = x+y ∧ (add k x y).ops ≤ budget k := by
  refine ⟨?_, (signed_cost k (reprInt x) (reprInt y)).1⟩
  simp only [add, combine_spec (mag_lt hx) (mag_lt hy), reprInt_denote]

theorem sub_spec (hx : x.natAbs ≤ 2^k) (hy : y.natAbs ≤ 2^k) :
    (sub k x y).val = x-y ∧ (sub k x y).ops ≤ budget k := by
  refine ⟨?_, (signed_cost k (reprInt x) (reprInt y)).2.1⟩
  have hs := combine_spec (x := reprInt x) (y := (reprInt y).flip) (mag_lt hx) (mag_lt hy)
  simp only [sub, hs, Signed.flip_denote, reprInt_denote, sub_eq_add_neg]

theorem mul_spec (hx : x.natAbs ≤ 2^k) (hy : y.natAbs ≤ 2^k) :
    (mul k x y).val = x*y ∧ (mul k x y).ops ≤ budget k := by
  refine ⟨?_, (signed_cost k (reprInt x) (reprInt y)).2.2.1⟩
  simp only [mul, product_spec (mag_lt hx) (mag_lt hy), reprInt_denote]

theorem lt_spec (hx : x.natAbs ≤ 2^k) (hy : y.natAbs ≤ 2^k) :
    (lt k x y).val = decide (x<y) ∧ (lt k x y).ops ≤ budget k := by
  refine ⟨?_, (signed_cost k (reprInt x) (reprInt y)).2.2.2⟩
  simp only [lt, less_spec (mag_lt hx) (mag_lt hy), reprInt_denote]

theorem nat_lt_spec {a b : ℕ} (ha : a ≤ 2^k) (hb : b ≤ 2^k) :
    (lt k a b).val = decide (a<b) ∧ (lt k a b).ops ≤ budget k := by
  simpa using lt_spec (x := a) (y := b) (k := k) (by simpa) (by simpa)

end Paper.Seeded.BinaryCost
