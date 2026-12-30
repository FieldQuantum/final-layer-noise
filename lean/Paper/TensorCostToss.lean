import Paper.IntegerQuery

/-! Sampling a rounded conditional without a division. The two numerators
are integers on the same grid, including a common zero denominator. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Paper.IntegerQuery

/-- A fixed word budget for computing the scale, denominator, successor,
two products, branching, comparison and copying the output. -/
def tossCost : ℕ := 12

def toss (b u v : ℕ) (word : Fin (2^b)) : Bool :=
  let den := u+v
  let next := word.val+1
  let scale := 2^b
  if den = 0 then decide (scale < next*2) else decide (u*scale < next*den)

/-- The strict comparison gives exactly the integer floor convention, even at
a tie. The fallback also works at zero random bits. -/
theorem toss_eq (b u v : ℕ) (word : Fin (2^b)) :
    toss b u v word = decide (tickets b u v ≤ word.val) := by
  have h (x k : ℕ) (hk : 0 < k) : x / k ≤ word.val ↔ x < (word.val+1)*k :=
    Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul hk)
  by_cases he : u+v = 0
  · simp only [toss, tickets, if_pos he, h _ 2 (by decide)]
  · simp only [toss, tickets, if_neg he, h _ _ (Nat.pos_of_ne_zero he)]

/-- A common upper bound on both branches, before any test has been made. -/
structure TossFits (b u v : ℕ) (word : Fin (2^b)) (W : ℕ) : Prop where
  lhs : u ≤ 2^W
  rhs : v ≤ 2^W
  den : u+v ≤ 2^W
  random : word.val ≤ 2^W
  next : word.val+1 ≤ 2^W
  scale : 2^b ≤ 2^W
  double : (word.val+1)*2 ≤ 2^W
  weighted : u*2^b ≤ 2^W
  comparison : (word.val+1)*(u+v) ≤ 2^W

theorem toss_size {b u v B : ℕ} (word : Fin (2^b)) (hu : u ≤ 2^B) (hv : v ≤ 2^B) :
    TossFits b u v word (B+b+2) := by
  have hb : 2^b ≤ (2:ℕ)^(B+b+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB : 2^B ≤ (2:ℕ)^(B+b+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : u+v ≤ 2^(B+1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add hu hv
  have hw : word.val + 1 ≤ 2^b := word.isLt
  refine ⟨hu.trans hB, hv.trans hB,
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega)), word.isLt.le.trans hb,
    hw.trans hb, hb, ?_, ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ hw).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul_right _ hu).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul hw hd).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Paper.TensorCost
