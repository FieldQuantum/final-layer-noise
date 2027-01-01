import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restoring division and square root on finite binary words

Words are represented by naturals. The bit operations are reading a low
digit, removing that digit, and writing a low digit, together with Boolean
gates. The cost field charges these operations, branching, and enough copies
to preserve the operands of a trial subtraction. All iteration bounds are
fixed before evaluating the input words.

Division reads one binary digit per round. Square root reads two digits per
round and may process extra leading zeros. Both emit one new digit per round.
The quotient, remainder and square-root functions in the specifications do
not occur as large-operand primitives in the implementations.
-/

set_option autoImplicit false

namespace Paper.TensorCost.Bit

private structure Difference where
  word : ℕ
  borrow : Bool
  cost : ℕ

private def low (x : ℕ) := decide (x % 2 = 1)
private def bitOut (a b c : Bool) := (a ^^ b) ^^ c
private def borrowOut (a b c : Bool) := (!a && (b || c)) || (b && c)

private theorem low_val (x : ℕ) : 2*(x/2) + (low x).toNat = x := by
  by_cases h : x % 2 = 1 <;> simp [low,h] <;> omega

private theorem digit_sub (a b c : Bool) :
    (bitOut a b c).toNat + b.toNat + c.toNat =
      a.toNat + 2 * (borrowOut a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- One pass from least to most significant digit. A round reads two
digits, removes two low digits, computes the difference and carry-out
with Boolean gates and writes one digit. -/
private def difference : ℕ → ℕ → ℕ → Bool → Difference
  | 0, _, _, c => ⟨0,c,1⟩
  | w+1, x, y, c =>
    let a := low x
    let b := low y
    let d := difference w (x/2) (y/2) (borrowOut a b c)
    ⟨2*d.word + (bitOut a b c).toNat, d.borrow, d.cost + 32⟩

private theorem difference_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) (c : Bool) :
    let d := difference w x y c
    d.word < 2^w ∧ d.word + y + c.toNat = x + 2^w*d.borrow.toNat ∧
      d.cost ≤ 32*(w+1) := by
  induction w generalizing x y c with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    simp [difference,hx0,hy0]
  | succ w ih =>
    rw [pow_succ] at hx hy
    let a := low x
    let b := low y
    have hi := ih (x := x/2) (y := y/2) (by omega) (by omega) (borrowOut a b c)
    let d := difference w (x/2) (y/2) (borrowOut a b c)
    obtain ⟨hword,he,hcost⟩ := hi
    rw [difference]
    dsimp only
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · have h₀ : (bitOut a b c).toNat ≤ 1 := by cases bitOut a b c <;> decide
      change 2*d.word + (bitOut a b c).toNat < _
      change d.word < 2^w at hword
      omega
    · change 2*d.word + (bitOut a b c).toNat + y + c.toNat =
        x + 2^w*2*d.borrow.toNat
      change d.word + y/2 + (borrowOut a b c).toNat = x/2 + 2^w*d.borrow.toNat at he
      have ex : 2*(x/2) + a.toNat = x := low_val x
      have ey : 2*(y/2) + b.toNat = y := low_val y
      linarith only [ex,ey,he,digit_sub a b c]
    · change d.cost + 32 ≤ _
      change d.cost ≤ 32*(w+1) at hcost
      omega

private structure Acc where
  q : ℕ
  r : ℕ
  cost : ℕ

/-- If the subtraction underflows, restore the original remainder and
write zero. Otherwise retain the difference and write one. The two extra
digits suffice for the radix-four update. The additional charge includes
copies of the two trial operands, branch selection and digit operations. -/
private def trial (w q r t cost : ℕ) : Acc :=
  let d := difference (w+2) r t false
  let total := cost + d.cost + 8*(w+3) + 32
  if d.borrow then ⟨2*q,r,total⟩ else ⟨2*q+1,d.word,total⟩

private theorem trial_spec {w r t : ℕ} (hr : r < 2^(w+2)) (ht : t < 2^(w+2))
    (q cost : ℕ) :
    let s := trial w q r t cost
    (if t ≤ r then s.q = 2*q+1 ∧ s.r = r-t else s.q = 2*q ∧ s.r = r) ∧
      s.cost ≤ cost + 192*(w+1) := by
  let d := difference (w+2) r t false
  obtain ⟨hw,he,hc⟩ := difference_spec hr ht false
  change d.word < 2^(w+2) at hw
  change d.word + t + 0 = r + 2^(w+2)*d.borrow.toNat at he
  change d.cost ≤ 32*(w+2+1) at hc
  unfold trial
  change (let s := if d.borrow then Acc.mk (2*q) r (cost + d.cost + 8*(w+3) + 32)
      else Acc.mk (2*q+1) d.word (cost + d.cost + 8*(w+3) + 32)
    (if t ≤ r then s.q = 2*q+1 ∧ s.r = r-t else s.q = 2*q ∧ s.r = r) ∧
      s.cost ≤ cost + 192*(w+1))
  cases h : d.borrow with
  | false =>
    simp only [h,Bool.toNat_false,mul_zero] at he
    simp [show t ≤ r by omega, show d.word = r-t by omega]
    omega
  | true =>
    simp only [h,Bool.toNat_true,mul_one] at he
    simp [show ¬ t ≤ r by omega]
    omega

/-- Restoring binary division with a positive divisor. The accumulator always
contains the quotient and remainder of the prefix already processed. -/
private def divideDigits (w y : ℕ) : ℕ → ℕ → Acc
  | 0, _ => ⟨0,0,2⟩
  | k+1, x =>
    let s := divideDigits w y k (x/2)
    trial w s.q (2*s.r + x%2) y s.cost

private theorem divideDigits_spec {w y k x : ℕ} (hy : y < 2^w) (hpos : 0 < y)
    (hk : k ≤ w) (hx : x < 2^k) :
    let s := divideDigits w y k x
    s.r + y*s.q = x ∧ s.r < y ∧ s.cost ≤ 2 + 192*(w+1)*k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [divideDigits,hx0,hpos]
  | succ k ih =>
    rw [pow_succ] at hx
    let s := divideDigits w y k (x/2)
    obtain ⟨he,hr,hc⟩ := ih (x := x/2) (by omega) (by omega)
    change s.r + y*s.q = x/2 at he
    change s.r < y at hr
    change s.cost ≤ 2 + 192*(w+1)*k at hc
    have hs : 2*s.r + x%2 < 2^(w+2) := by rw [pow_succ, pow_succ]; omega
    have ht : y < 2^(w+2) := by rw [pow_succ, pow_succ]; omega
    obtain ⟨hj,hj'⟩ := trial_spec hs ht s.q s.cost
    let u := trial w s.q (2*s.r + x%2) y s.cost
    change u.r + y*u.q = x ∧ u.r < y ∧ u.cost ≤ 2 + 192*(w+1)*(k+1)
    have hu : u.cost ≤ 2 + 192*(w+1)*(k+1) := by
      rw [Nat.mul_succ]
      exact hj'.trans (by omega)
    have hd : 2*(x/2) + x%2 = x := Nat.div_add_mod x 2
    by_cases h : y ≤ 2*s.r + x%2
    · rw [if_pos h] at hj
      have hq : u.q = 2*s.q+1 := hj.1
      have hrem : u.r = 2*s.r + x%2 - y := hj.2
      refine ⟨?_, by omega, hu⟩
      rw [hq]
      have hsub : u.r + y = 2*s.r + x%2 := by omega
      linarith only [he, hd, hsub]
    · rw [if_neg h] at hj
      have hq : u.q = 2*s.q := hj.1
      have hrem : u.r = 2*s.r + x%2 := hj.2
      refine ⟨?_, by omega, hu⟩
      rw [hq]
      linarith only [he,hd,hrem]

/-- Division by zero follows the natural-number convention. Testing the
divisor for zero is itself a charged pass over its digits. -/
def divMod (w x y : ℕ) : (ℕ × ℕ) × ℕ :=
  let d := difference w 0 y false
  let overhead := d.cost + 4*(w+1)
  if d.borrow then
    let s := divideDigits w y w x
    ((s.q,s.r),s.cost + overhead)
  else ((0,x),overhead)

theorem divMod_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (divMod w x y).1 = (x/y,x%y) ∧ (divMod w x y).2 ≤ 1024*(w+1)^2 := by
  let d := difference w 0 y false
  obtain ⟨hw,he,hc⟩ := difference_spec (x := 0) (by omega) hy false
  change d.word < 2^w at hw
  change d.word + y + 0 = 0 + 2^w*d.borrow.toNat at he
  change d.cost ≤ 32*(w+1) at hc
  unfold divMod
  cases h : d.borrow with
  | false =>
    simp only [h,Bool.toNat_false,mul_zero] at he
    have hy0 : y = 0 := by omega
    simp only [show (difference w 0 y false).borrow = false from h,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [hy0], ?_⟩
    change d.cost + 4*(w+1) ≤ _
    nlinarith only [hc]
  | true =>
    simp only [h,Bool.toNat_true,mul_one] at he
    have hy0 : 0 < y := by omega
    simp only [show (difference w 0 y false).borrow = true from h, ↓reduceIte]
    obtain ⟨h₁,h₂,h₃⟩ := divideDigits_spec hy hy0 le_rfl hx
    have hqr := (Nat.div_mod_unique hy0).mpr ⟨h₁,h₂⟩
    refine ⟨Prod.ext hqr.1.symm hqr.2.symm, ?_⟩
    change (divideDigits w y w x).cost + (d.cost + 4*(w+1)) ≤ _
    nlinarith only [hc,h₃]

/-- Unsigned quotient, including the zero-denominator case. -/
def div (w x y : ℕ) : ℕ × ℕ :=
  let z := divMod w x y
  (z.1.1,z.2)

theorem div_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (div w x y).1 = x/y ∧ (div w x y).2 ≤ 1024*(w+1)^2 :=
  ⟨congrArg Prod.fst (divMod_spec hx hy).1, (divMod_spec hx hy).2⟩

/-- Digit-by-digit square root. If the current root is q, writing a new one
rather than zero costs an additional 4q+1 in the squared value. These
operations use digit writes only, with no multiplication of long words. -/
private def rootDigits (w : ℕ) : ℕ → ℕ → Acc
  | 0, _ => ⟨0,0,2⟩
  | k+1, x =>
    let s := rootDigits w k (x/2/2)
    let next := 2 * (2*s.r + (x/2)%2) + x%2
    trial w s.q next (2*(2*s.q)+1) s.cost

private theorem rootDigits_spec {w k x : ℕ} (hk : k ≤ w) (hx : x < 2^k) :
    let s := rootDigits w k x
    s.r + s.q*s.q = x ∧ s.r ≤ 2*s.q ∧ s.cost ≤ 2 + 192*(w+1)*k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [rootDigits,hx0]
  | succ k ih =>
    have hxw : x < 2^w := hx.trans_le (Nat.pow_le_pow_right (by decide) hk)
    rw [pow_succ] at hx
    let s := rootDigits w k (x/2/2)
    obtain ⟨he,hr,hc⟩ := ih (x := x/2/2) (by omega) (by omega)
    change s.r + s.q*s.q = x/2/2 at he
    change s.r ≤ 2*s.q at hr
    change s.cost ≤ 2 + 192*(w+1)*k at hc
    let r := 2*(2*s.r + (x/2)%2) + x%2
    let t := 2*(2*s.q)+1
    have hs : r < 2^(w+2) := by
      unfold r
      rw [pow_succ,pow_succ]
      omega
    have ht : t < 2^(w+2) := by
      have := Nat.le_mul_self s.q
      unfold t
      rw [pow_succ,pow_succ]
      omega
    obtain ⟨hj,hj'⟩ := trial_spec hs ht s.q s.cost
    let u := trial w s.q r t s.cost
    change u.r + u.q*u.q = x ∧ u.r ≤ 2*u.q ∧ u.cost ≤ 2 + 192*(w+1)*(k+1)
    have hu : u.cost ≤ 2 + 192*(w+1)*(k+1) := by
      rw [Nat.mul_succ]
      exact hj'.trans (by omega)
    have hx' : r + 4*(s.q*s.q) = x := by unfold r; omega
    have hr' : r ≤ 8*s.q+3 := by unfold r; omega
    have ht' : t = 4*s.q+1 := by unfold t; omega
    by_cases h : t ≤ r
    · rw [if_pos h] at hj
      have hq : u.q = 2*s.q+1 := hj.1
      have hrem : u.r = r-t := hj.2
      refine ⟨?_, by omega, hu⟩
      have hsub : u.r+t = r := by omega
      rw [hq]
      linarith only [hx',ht',hsub]
    · rw [if_neg h] at hj
      have hq : u.q = 2*s.q := hj.1
      have hrem : u.r = r := hj.2
      refine ⟨?_, by omega, hu⟩
      rw [hq]
      linarith only [hx',hrem]

/-- Integer part of a square root, computed with one charged trial per digit. -/
def sqrt (w x : ℕ) : ℕ × ℕ :=
  let s := rootDigits w w x
  (s.q,s.cost)

theorem sqrt_spec {w x : ℕ} (hx : x < 2^w) :
    (sqrt w x).1 = Nat.sqrt x ∧ (sqrt w x).2 ≤ 1024*(w+1)^2 := by
  obtain ⟨he,hr,hc⟩ := rootDigits_spec le_rfl hx
  unfold sqrt
  dsimp only
  refine ⟨Nat.eq_sqrt.mpr ⟨by omega,?_⟩, ?_⟩
  · nlinarith only [he,hr]
  · nlinarith only [hc]

/-- For a negative input `-(u+1)`, Euclidean division by a positive
integer `v` gives `-(u/v+1)`. This is a sign conversion using the two
integer constructors. The charge allows linear-time conversions from and
to a sign and magnitude, including a ripple increment or decrement. -/
private def byPositive (w : ℕ) (x : ℤ) (v : ℕ) : ℤ × ℕ :=
  match x with
  | .ofNat u =>
    let z := div w u v
    (.ofNat z.1,z.2 + 128*(w+1))
  | .negSucc u =>
    let z := div w u v
    (.negSucc z.1,z.2 + 128*(w+1))

private theorem byPositive_spec {w v : ℕ} {x : ℤ} (hx : x.natAbs < 2^w)
    (hy : v+1 < 2^w) :
    (byPositive w x (v+1)).1 = x/(↑(v+1) : ℤ) ∧
      (byPositive w x (v+1)).2 ≤ 2048*(w+1)^2 := by
  cases x with
  | ofNat u =>
    obtain ⟨he,hc⟩ := div_spec (x := u) hx hy
    change Int.ofNat (div w u (v+1)).1 = _ ∧ (div w u (v+1)).2 + 128*(w+1) ≤ _
    exact ⟨congrArg Int.ofNat he, by nlinarith only [hc]⟩
  | negSucc u =>
    have hu : u < 2^w := by change u+1 < 2^w at hx; omega
    obtain ⟨he,hc⟩ := div_spec hu hy
    change Int.negSucc (div w u (v+1)).1 = _ ∧ (div w u (v+1)).2 + 128*(w+1) ≤ _
    exact ⟨congrArg Int.negSucc he, by nlinarith only [hc]⟩

/-- Signed Euclidean division. The extra linear allowance covers the test
for a zero divisor and sign changes, including negative denominators. -/
def ediv (w : ℕ) (x y : ℤ) : ℤ × ℕ :=
  match y with
  | .ofNat 0 => (0,128*(w+1))
  | .ofNat (v+1) =>
    let z := byPositive w x (v+1)
    (z.1,z.2 + 128*(w+1))
  | .negSucc v =>
    let z := byPositive w x (v+1)
    (-z.1,z.2 + 128*(w+1))

theorem ediv_all_spec {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (ediv w x y).1 = x/y ∧ (ediv w x y).2 ≤ 4096*(w+1)^2 := by
  cases y with
  | ofNat v =>
    cases v with
    | zero =>
      change (0 : ℤ) = x/0 ∧ 128*(w+1) ≤ _
      exact ⟨(Int.ediv_zero _).symm, by nlinarith⟩
    | succ v =>
      obtain ⟨he,hc⟩ := byPositive_spec (v := v) hx hy
      exact ⟨he, show (byPositive w x (v+1)).2 + 128*(w+1) ≤ _ by nlinarith only [hc]⟩
  | negSucc v =>
    obtain ⟨he,hc⟩ := byPositive_spec (v := v) hx hy
    refine ⟨?_, show (byPositive w x (v+1)).2 + 128*(w+1) ≤ _ by nlinarith only [hc]⟩
    change -(byPositive w x (v+1)).1 = x / (-(↑(v+1) : ℤ))
    rw [he,Int.ediv_neg]

theorem ediv_spec {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w)
    (_hpos : 0 < y) :
    (ediv w x y).1 = x/y ∧ (ediv w x y).2 ≤ 4096*(w+1)^2 :=
  ediv_all_spec hx hy

end Paper.TensorCost.Bit
