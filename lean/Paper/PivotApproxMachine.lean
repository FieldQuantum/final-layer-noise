import Paper.PivotApproxSizes
import Paper.IntegerSearch
import Paper.TensorCostSigned

/-!
# Fixed-precision bit algorithms for the qubit pivot

Each component uses counted shifts, integer arithmetic, restoring square
roots and Euclidean division. The vector is scaled once and both norms are
shared among the three components. The cost covers all signed inputs fitting
the input width, including the zero vector.
-/

set_option autoImplicit false

namespace Paper.PivotApprox
open Paper.TensorCost

variable {w n r k : ℕ} {a b c u0 x y : ℤ}

/-- Form the scale word by shifting one and multiply a signed integer by it. -/
def shift (w k : ℕ) (a : ℤ) : ℤ × ℕ :=
  let p := Bit.shl w 1 k
  let z := Bit.imul w p.1 a
  (z.1,p.2 + z.2 + 16*(w+1))

theorem shift_spec (hk : k < w) (ha : a.natAbs < 2^w) :
    (shift w k a).1 = 2^k*a ∧ (shift w k a).2 ≤ 512*(w+1)^2 := by
  have hw : 1 < (2 : ℕ)^w := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨hp,hc⟩ := Bit.shl_spec hw k
  rw [one_mul] at hp
  have h₁ : ((↑(2^k : ℕ)) : ℤ).natAbs < 2^w := by
    rw [Int.natAbs_natCast]
    exact Nat.pow_lt_pow_right (by decide) hk
  obtain ⟨he,hm⟩ := Bit.imul_spec h₁ ha
  simp only [shift,hp,he]
  exact ⟨by push_cast; rfl, by nlinarith only [hc,hm,hk]⟩

/-- Three word products, two additions with carry digits, and a restoring
square root. Magnitudes suffice because all three terms are squares. -/
def normBits (w : ℕ) (a b c : ℤ) : ℤ × ℕ :=
  let x := Bit.mul w a.natAbs a.natAbs
  let y := Bit.mul w b.natAbs b.natAbs
  let z := Bit.mul w c.natAbs c.natAbs
  let s := Bit.add (2*w) x.1 y.1
  let t := Bit.add (2*w+1) s.1 z.1
  let v := Bit.sqrt (2*w+2) t.1
  (v.1, x.2 + y.2 + z.2 + s.2 + t.2 + v.2 + 64*(w+1))

theorem normBits_spec (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w)
    (hc : c.natAbs < 2^w) :
    (normBits w a b c).1 = normFloor a b c ∧
      (normBits w a b c).2 ≤ 16384*(w+1)^2 := by
  obtain ⟨h₁,k₁⟩ := Bit.mul_spec ha ha
  obtain ⟨h₂,k₂⟩ := Bit.mul_spec hb hb
  obtain ⟨h₃,k₃⟩ := Bit.mul_spec hc hc
  have hx := square_size ha
  have hy := square_size hb
  have hz := square_size hc
  have hs : a.natAbs*a.natAbs + b.natAbs*b.natAbs < 2^(2*w+1) := by
    rw [pow_succ]
    omega
  have ht : a.natAbs*a.natAbs + b.natAbs*b.natAbs + c.natAbs*c.natAbs < 2^(2*w+2) := by
    rw [pow_succ,pow_succ]
    omega
  obtain ⟨h₄,k₄⟩ := Bit.add_spec hx hy
  obtain ⟨h₅,k₅⟩ := Bit.add_spec hs
    (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨h₆,k₆⟩ := Bit.sqrt_spec ht
  simp only [normBits,h₁,h₂,h₃,h₄,h₅,h₆,normFloor,sum_squares]
  exact ⟨trivial, by nlinarith only [k₁,k₂,k₃,k₄,k₅,k₆]⟩

/-- The rounding numerator may occupy a double-width word plus a carry.
A negative component uses Euclidean signed division. -/
def roundBits (w r : ℕ) (h a : ℤ) : ℤ × ℕ :=
  let p := shift w (r+2) a
  let t := Bit.iadd (2*w) p.1 h
  let d := Bit.iadd w h h
  let z := Bit.ediv (2*w+1) t.1 d.1
  (z.1, p.2 + t.2 + d.2 + z.2 + 32*(w+1))

theorem roundBits_spec {h : ℤ} (hr : r+2 < w) (hh : h.natAbs < 2^w)
    (ha : a.natAbs < 2^w) :
    (roundBits w r h a).1 = roundRatio r h a ∧
      (roundBits w r h a).2 ≤ 32768*(w+1)^2 := by
  have hp := widen (shift_size (r+2) ha) (show w+(r+2) ≤ 2*w by omega)
  have hh' := widen hh (show w ≤ 2*w by omega)
  have ht := add_size hp hh'
  have hd := widen (add_size hh hh) (show w+1 ≤ 2*w+1 by omega)
  obtain ⟨h₁,k₁⟩ := shift_spec hr ha
  obtain ⟨h₂,k₂⟩ := Bit.iadd_spec hp hh'
  obtain ⟨h₃,k₃⟩ := Bit.iadd_spec hh hh
  obtain ⟨h₄,k₄⟩ := Bit.ediv_all_spec ht hd
  simp only [roundBits,h₁,h₂,h₃,h₄]
  refine ⟨?_,by nlinarith only [k₁,k₂,k₃,k₄]⟩
  rw [roundRatio,RotationTable.nearest,pow_succ' (2 : ℤ) (r+1),two_mul h]

/-- The input magnitude width is n. All three components reuse the two
square-root results. The extra linear charge allows copies of the shared words. -/
def machine (n r : ℕ) (u0 x y : ℤ) : (ℤ × ℤ × ℤ) × ℕ :=
  let w := width n r
  let a := shift w (r+8) u0
  let b := shift w (r+9) x
  let c := shift w (r+9) y
  let g := normBits w a.1 b.1 c.1
  let u := Bit.iadd w g.1 a.1
  let m := normBits w u.1 b.1 c.1
  let z₁ := roundBits w r m.1 u.1
  let z₂ := roundBits w r m.1 b.1
  let z₃ := roundBits w r m.1 c.1
  ((z₁.1,z₂.1,z₃.1),
    a.2+b.2+c.2+g.2+u.2+m.2+z₁.2+z₂.2+z₃.2+128*(w+1))

theorem machine_spec (r : ℕ) (hu : u0.natAbs < 2^n) (hx : x.natAbs < 2^n)
    (hy : y.natAbs < 2^n) :
    (machine n r u0 x y).1 = approx r u0 x y ∧
      (machine n r u0 x y).2 ≤ 262144*(n+r+17)^2 := by
  have hw : n ≤ width n r := by unfold width; omega
  have hr : r+2 < width n r := by unfold width; omega
  have hr₈ : r+8 < width n r := by unfold width; omega
  have hr₉ : r+9 < width n r := by unfold width; omega
  obtain ⟨ha,hb,hc,hg,hl,hd⟩ := pivot_sizes r hu hx hy
  obtain ⟨h₁,k₁⟩ := shift_spec hr₈ (widen hu hw)
  obtain ⟨h₂,k₂⟩ := shift_spec hr₉ (widen hx hw)
  obtain ⟨h₃,k₃⟩ := shift_spec hr₉ (widen hy hw)
  obtain ⟨h₄,k₄⟩ := normBits_spec ha hb hc
  obtain ⟨h₅,k₅⟩ := Bit.iadd_spec hg ha
  obtain ⟨h₆,k₆⟩ := normBits_spec hl hb hc
  obtain ⟨h₇,k₇⟩ := roundBits_spec hr hd hl
  obtain ⟨h₈,k₈⟩ := roundBits_spec hr hd hb
  obtain ⟨h₉,k₉⟩ := roundBits_spec hr hd hc
  have hcross (z : ℤ) : 2^(r+9)*z = cross r z := by rw [cross,scale,pow_succ' (2 : ℤ) (r+8)]
  rw [hcross] at h₂ h₃
  change _ = scale r*u0 at h₁
  change _ = lead r u0 x y at h₅
  change _ = den r u0 x y at h₆
  simp only [machine,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
  refine ⟨rfl, ?_⟩
  have hm : n+r+17 = width n r + 1 := rfl
  rw [hm]
  have hh : width n r + 1 ≤ (width n r + 1)^2 := Nat.le_self_pow (by decide) _
  omega

end Paper.PivotApprox
