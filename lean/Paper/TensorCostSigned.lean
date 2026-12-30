import Paper.TensorCostBit
import Mathlib.Data.Int.Basic

/-! Signed words are a sign bit and the digits of the magnitude. Extra linear
charges cover copying or sign conversions as well as the zero convention. -/
set_option autoImplicit false
namespace Paper.TensorCost.Bit

private def negative : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

private def diffSign (w a b : ℕ) : ℤ × ℕ :=
  let test := le w b a
  if test.1 then
    let z := sub w a b
    (z.1, test.2 + z.2 + 16*(w+1))
  else
    let z := sub w b a
    (-(z.1 : ℤ), test.2 + z.2 + 16*(w+1))

private theorem diffSign_spec {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    (diffSign w a b).1 = (a : ℤ) - b ∧ (diffSign w a b).2 ≤ 80*(w+1) := by
  obtain ⟨he, hc⟩ := le_spec hb ha
  unfold diffSign
  by_cases h : b ≤ a
  · obtain ⟨hs, hw⟩ := sub_spec ha hb
    simp only [he, decide_eq_true_eq, if_pos h, hs]
    exact ⟨by omega, by omega⟩
  · obtain ⟨hs, hw⟩ := sub_spec hb ha
    simp only [he, decide_eq_true_eq, if_neg h, hs]
    exact ⟨by omega, by omega⟩

def iadd (w : ℕ) (x y : ℤ) : ℤ × ℕ :=
  if negative x = negative y then
    let t := add w x.natAbs y.natAbs
    (if negative x then -(t.1 : ℤ) else t.1, t.2 + 16*(w+1))
  else if negative x then diffSign w y.natAbs x.natAbs else diffSign w x.natAbs y.natAbs

private theorem iadd_linear {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (iadd w x y).1 = x+y ∧ (iadd w x y).2 ≤ 80*(w+1) := by
  obtain ⟨he,hc⟩ := add_spec hx hy
  obtain ⟨ha,ha'⟩ := diffSign_spec hx hy
  obtain ⟨hb,hb'⟩ := diffSign_spec hy hx
  cases x <;> cases y <;>
    simp only [iadd, negative, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
      he, ha, hb] <;> constructor
  all_goals try omega
  all_goals simp only [Int.ofNat_eq_natCast, Int.natAbs_ofNat, Int.natAbs_negSucc]
  all_goals omega

theorem iadd_spec {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (iadd w x y).1 = x+y ∧ (iadd w x y).2 ≤ 256*(w+1)^2 := by
  obtain ⟨he,hc⟩ := iadd_linear hx hy
  exact ⟨he, hc.trans (by nlinarith)⟩

def isub (w : ℕ) (x y : ℤ) : ℤ × ℕ :=
  let d := iadd w x (-y)
  (d.1, d.2 + 16*(w+1))

theorem isub_spec {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (isub w x y).1 = x-y ∧ (isub w x y).2 ≤ 256*(w+1)^2 := by
  obtain ⟨he,hc⟩ := iadd_linear hx (show (-y).natAbs < 2^w by rwa [Int.natAbs_neg])
  simp only [isub]
  exact ⟨he.trans (sub_eq_add_neg _ _).symm, by nlinarith only [hc]⟩

def imul (w : ℕ) (x y : ℤ) : ℤ × ℕ :=
  let t := mul w x.natAbs y.natAbs
  (if negative x ^^ negative y then -(t.1 : ℤ) else t.1, t.2 + 16*(w+1))

theorem imul_spec {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (imul w x y).1 = x*y ∧ (imul w x y).2 ≤ 256*(w+1)^2 := by
  obtain ⟨he,hc⟩ := mul_spec hx hy
  simp only [imul, he, Nat.cast_mul]
  constructor
  · cases x <;> cases y <;>
      simp only [negative, Int.ofNat_eq_natCast, Int.natAbs_ofNat, Int.natAbs_negSucc] <;>
      simp [Int.negSucc_eq] <;> ring
  · nlinarith only [hc]

theorem imul_size {w : ℕ} {x y : ℤ} (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (imul w x y).1.natAbs < 2^(2*w) := by
  rw [(imul_spec hx hy).1, Int.natAbs_mul, two_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

end Paper.TensorCost.Bit
