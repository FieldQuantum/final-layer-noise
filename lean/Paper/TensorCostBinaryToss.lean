import Paper.TensorCostQuery

/-! The ticket comparison on binary operands. The zero-mass branch tests the
same fair fallback as the integer reference, even when the seed is empty. -/
set_option autoImplicit false
namespace Paper.TensorCost

variable {W K b u v : ℕ}

def bitToss (W b u v : ℕ) (word : Fin (2^b)) : Bool × ℕ :=
  let den := Bit.add W u v
  let next := Bit.add W word.val 1
  let scale := Bit.shl W 1 b
  let test := Bit.le W den.1 0
  let x := if test.1 then (scale.1,0) else Bit.mul W u scale.1
  let y := Bit.mul W next.1 (if test.1 then 2 else den.1)
  let z := Bit.lt W x.1 y.1
  (z.1, den.2 + next.2 + scale.2 + test.2 + x.2 + y.2 + z.2 + 3*opCost W)

private theorem toss_work {d n s t x y z : ℕ}
    (hd : d ≤ 32*(W+1)) (hn : n ≤ 32*(W+1)) (hs : s ≤ 2*(W+b+1)) (hb : b ≤ W)
    (ht : t ≤ 32*(W+1)) (hx : x ≤ 128*(W+1)^2) (hy : y ≤ 128*(W+1)^2)
    (hz : z ≤ 32*(W+1)) :
    d+n+s+t+x+y+z+3*opCost W ≤ tossCost*opCost W := by
  unfold tossCost opCost
  nlinarith only [hd, hn, hs, hb, ht, hx, hy, hz]

theorem bitToss_refines (word : Fin (2^b)) (hs : TossFits b u v word K)
    (hk : K < W) (hK : 2 ≤ K) :
    Refines W (bitToss W b u v word) (toss b u v word, tossCost) := by
  have hpow : (2:ℕ)^K < 2^W := Nat.pow_lt_pow_right (by decide) hk
  have h₁ : 1 < (2:ℕ)^W := Nat.one_le_two_pow.trans_lt hpow
  have h₂ : 2 < (2:ℕ)^W := by
    exact lt_trans (by decide : 2 < (2:ℕ)^2) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hb : b ≤ W := by
    by_contra! h
    exact (not_le.mpr (hs.scale.trans_lt hpow)) (Nat.pow_le_pow_right (by decide) h.le)
  have hd := Bit.add_spec (hs.lhs.trans_lt hpow) (hs.rhs.trans_lt hpow)
  have hn := Bit.add_spec (hs.random.trans_lt hpow) h₁
  have hscale := Bit.shl_spec h₁ b
  have ht := Bit.le_spec (hs.den.trans_lt hpow) (Nat.zero_lt_of_lt h₁)
  simp only [bitToss, Refines, hd.1, hn.1, hscale.1, one_mul, ht.1, Nat.le_zero,
    decide_eq_true_eq, toss]
  by_cases he : u+v = 0
  · have hy := Bit.mul_spec (hs.next.trans_lt hpow) h₂
    have hz := Bit.lt_spec (hs.scale.trans_lt hpow) (hs.double.trans_lt hpow)
    simp only [if_pos he, hy.1]
    exact ⟨hz.1, toss_work hd.2 hn.2 hscale.2 hb ht.2 (Nat.zero_le _) hy.2 hz.2⟩
  · have hx := Bit.mul_spec (hs.lhs.trans_lt hpow) (hs.scale.trans_lt hpow)
    have hy := Bit.mul_spec (hs.next.trans_lt hpow) (hs.den.trans_lt hpow)
    have hz := Bit.lt_spec (hs.weighted.trans_lt hpow) (hs.comparison.trans_lt hpow)
    simp only [if_neg he, hx.1, hy.1]
    exact ⟨hz.1, toss_work hd.2 hn.2 hscale.2 hb ht.2 hx.2 hy.2 hz.2⟩

end Paper.TensorCost
