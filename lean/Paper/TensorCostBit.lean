import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary word operations for the strip simulation

As in the restoring divider, naturals encode binary words. Reading and
removing the low digit, writing a low digit, Boolean gates and branching
are bit operations. Recursion runs over a prescribed width. A return
address or loop index need not be encoded in every cell. The straight-line
loops can be unrolled at the specified width. The last component counts a
padded number of bit operations and is not used by the arithmetic.
-/
set_option autoImplicit false
namespace Paper.TensorCost.Bit

private def digit (x : ℕ) : Bool := decide (x%2 = 1)

private theorem digit_value (x : ℕ) : 2*(x/2)+(digit x).toNat = x := by
  by_cases h : x%2 = 1 <;> simp [digit, h] <;> omega

private def majority (a b c : Bool) : Bool := (a && b) || ((a ^^ b) && c)

private theorem fullAdder (a b c : Bool) :
    ((a ^^ b) ^^ c).toNat + 2*(majority a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- One row of a ripple adder. In difference mode complement the second word
and omit the high carry from the output word, retaining it as a flag. -/
private def ripple (diff : Bool) : ℕ → ℕ → ℕ → Bool → (ℕ × Bool) × ℕ
  | 0, _, _, c => ((if diff then 0 else c.toNat, c), 2)
  | w+1, x, y, c =>
    let a := digit x
    let b := digit y ^^ diff
    let d := ripple diff w (x/2) (y/2) (majority a b c)
    ((2*d.1.1 + ((a ^^ b) ^^ c).toNat, d.1.2), d.2 + 24)

private theorem ripple_cost (diff : Bool) (w x y : ℕ) (c : Bool) :
    (ripple diff w x y c).2 = 24*w+2 := by
  induction w generalizing x y c with
  | zero => rfl
  | succ w ih =>
    simp only [ripple, ih]
    omega

private theorem plus_values {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) (c : Bool) :
    (ripple false w x y c).1.1 = x+y+c.toNat := by
  induction w generalizing x y c with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    simp [ripple, hx0, hy0]
  | succ w ih =>
    rw [pow_succ] at hx hy
    have hr := ih (x := x/2) (y := y/2) (by omega) (by omega)
      (majority (digit x) (digit y) c)
    simp only [ripple, Bool.xor_false, hr]
    linarith only [digit_value x, digit_value y, fullAdder (digit x) (digit y) c]

/-- Addition retains a possible carry, so the output may have w+1 digits. -/
def add (w x y : ℕ) : ℕ × ℕ :=
  let d := ripple false w x y false
  (d.1.1, d.2)

theorem add_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (add w x y).1 = x+y ∧ (add w x y).2 ≤ 32*(w+1) := by
  refine ⟨plus_values hx hy false, ?_⟩
  simp only [add, ripple_cost]
  omega

private theorem minus_values {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) (c : Bool) :
    let d := ripple true w x y c
    d.1.1 < 2^w ∧ d.1.1 + 2^w*d.1.2.toNat + y + 1 = x + 2^w + c.toNat := by
  induction w generalizing x y c with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    simp [ripple, hx0, hy0, Nat.add_comm]
  | succ w ih =>
    rw [pow_succ] at hx hy
    let a := digit x
    let b := digit y ^^ true
    let d := ripple true w (x/2) (y/2) (majority a b c)
    obtain ⟨hw, he⟩ := ih (x := x/2) (y := y/2) (by omega) (by omega) (majority a b c)
    change d.1.1 < 2^w at hw
    change d.1.1 + 2^w*d.1.2.toNat + y/2 + 1 = x/2 + 2^w + (majority a b c).toNat at he
    rw [ripple, pow_succ]
    dsimp only
    constructor
    · have hs : ((a ^^ b) ^^ c).toNat ≤ 1 := by cases (a ^^ b) ^^ c <;> decide
      change 2*d.1.1 + ((a ^^ b) ^^ c).toNat < _
      omega
    · change 2*d.1.1 + ((a ^^ b) ^^ c).toNat + 2^w*2*d.1.2.toNat + y + 1 = _
      have ex : 2*(x/2)+a.toNat = x := digit_value x
      have ey : b.toNat + (digit y).toNat = 1 := by
        unfold b
        cases digit y <;> decide
      linarith only [ex, ey, digit_value y, fullAdder a b c, he]

private theorem difference_values {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    let d := ripple true w x y true
    d.1.2 = decide (y ≤ x) ∧ (if d.1.2 then d.1.1 else 0) = x-y := by
  let d := ripple true w x y true
  obtain ⟨hw,he⟩ := minus_values hx hy true
  change d.1.1 < 2^w at hw
  change d.1.1 + 2^w*d.1.2.toNat + y + 1 = x + 2^w + 1 at he
  change d.1.2 = decide (y ≤ x) ∧ (if d.1.2 then d.1.1 else 0) = x-y
  cases h : d.1.2 with
  | false =>
    simp only [h, Bool.toNat_false, mul_zero] at he
    simp [show ¬y ≤ x by omega, Nat.sub_eq_zero_of_le (show x ≤ y by omega)]
  | true =>
    simp only [h, Bool.toNat_true, mul_one] at he
    simp [show y ≤ x by omega, show d.1.1 = x-y by omega]

/-- Truncated natural subtraction. -/
def sub (w x y : ℕ) : ℕ × ℕ :=
  let d := ripple true w x y true
  (if d.1.2 then d.1.1 else 0, d.2 + w + 1)

theorem sub_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (sub w x y).1 = x-y ∧ (sub w x y).2 ≤ 32*(w+1) := by
  refine ⟨(difference_values hx hy).2, ?_⟩
  simp only [sub, ripple_cost]
  omega

/-- A carry test after reversed subtraction. -/
def le (w x y : ℕ) : Bool × ℕ :=
  let d := ripple true w y x true
  (d.1.2, d.2)

theorem le_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (le w x y).1 = decide (x ≤ y) ∧ (le w x y).2 ≤ 32*(w+1) := by
  refine ⟨(difference_values hy hx).1, ?_⟩
  simp only [le, ripple_cost]
  omega

/-- Copy the original word and prepend k low zeros. -/
def shl (w x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x, 2*w+1)
  | k+1 =>
    let d := shl w x k
    (2*d.1, d.2+2)

theorem shl_spec {w x : ℕ} (_hx : x < 2^w) (k : ℕ) :
    (shl w x k).1 = x*2^k ∧ (shl w x k).2 ≤ 2*(w+k+1) := by
  induction k with
  | zero => simp [shl]; omega
  | succ k ih =>
    simp only [shl, ih.1, pow_succ]
    exact ⟨by ring, by omega⟩

def lt (w x y : ℕ) : Bool × ℕ :=
  let d := ripple true w x y true
  (!d.1.2, d.2+1)

theorem lt_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (lt w x y).1 = decide (x < y) ∧ (lt w x y).2 ≤ 32*(w+1) := by
  constructor
  · by_cases h : x < y
    · simp [lt, (difference_values hx hy).1, h, Nat.not_le.mpr h]
    · simp [lt, (difference_values hx hy).1, h, Nat.le_of_not_lt h]
  · simp only [lt, ripple_cost]
    omega

def min (w x y : ℕ) : ℕ × ℕ :=
  let d := le w x y
  (if d.1 then x else y, d.2 + 4*(w+1))

theorem min_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (min w x y).1 = Nat.min x y ∧ (min w x y).2 ≤ 64*(w+1) := by
  obtain ⟨he, hc⟩ := le_spec hx hy
  simp only [min, he, decide_eq_true_eq]
  exact ⟨Nat.min_def.symm, by omega⟩

/-- Multiply the higher digits first, shift by one and add a copy of the
multiplicand if the current digit is set. Each round includes a full copy
allowance, so the multiplicand can be reused without free duplication. -/
private def productLoop (w y : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | n+1, x =>
    let d := productLoop w y n (x/2)
    let a := add (2*w+1) (2*d.1) (if digit x then y else 0)
    (a.1, d.2 + a.2 + 8*(w+1))

private theorem productLoop_spec {w n x y : ℕ} (hn : n ≤ w) (hx : x < 2^n) (hy : y < 2^w) :
    (productLoop w y n x).1 = x*y ∧
      (productLoop w y n x).2 ≤ 1 + 72*(w+1)*n := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [productLoop, hx0]
  | succ n ih =>
    have hxw := hx.trans_le (Nat.pow_le_pow_right (by decide) hn)
    rw [pow_succ] at hx
    let d := productLoop w y n (x/2)
    obtain ⟨he, hc⟩ := ih (x := x/2) (by omega) (by omega)
    change d.1 = x/2*y at he
    change d.2 ≤ 1+72*(w+1)*n at hc
    have hprod : x*y < 2^(2*w) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hxw hy
    have hd : 2*d.1 < 2^(2*w+1) := by
      rw [he, ← Nat.mul_assoc, pow_succ]
      have := Nat.mul_le_mul_right y (show 2*(x/2) ≤ x by omega)
      omega
    have hb : (if digit x then y else 0) < 2^(2*w+1) := by
      exact lt_of_le_of_lt (by split <;> omega : (if digit x then y else 0) ≤ y)
        (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨hadd, hcost⟩ := add_spec hd hb
    unfold d at hadd hcost he hc
    simp only [productLoop, hadd]
    constructor
    · rw [he]
      have hbit : (if digit x then y else 0) = (digit x).toNat * y := by
        cases digit x <;> simp
      rw [hbit, ← Nat.mul_assoc, ← Nat.add_mul, digit_value]
    · rw [Nat.mul_succ (72*(w+1)) n]
      omega

def mul (w x y : ℕ) : ℕ × ℕ := productLoop w y w x

theorem mul_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (mul w x y).1 = x*y ∧ (mul w x y).2 ≤ 128*(w+1)^2 := by
  obtain ⟨he, hc⟩ := productLoop_spec le_rfl hx hy
  exact ⟨he, hc.trans (by nlinarith)⟩

end Paper.TensorCost.Bit
