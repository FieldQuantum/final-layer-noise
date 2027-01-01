import Paper.EffectData
import Paper.PivotApproxMachine

/-!
# Integer algorithms for the gap and rounded eigenvalues

The gap comparison and the square root use the very same integer
radicand. All four inputs are signed words at the entry precision b.
The bit costs count the digit algorithms from TensorCost.Bit, with
linear allowances for moving words and converting signs.
-/

set_option autoImplicit false
namespace Paper.EffectMachine
open Paper.EffectPrecision Paper.TensorCost
open Paper.PivotApprox (add_size square_size sum_squares widen)

variable {w b : ℕ} {a x y : ℤ} {H : Code}

/-- Three products followed by two additions, keeping both carry bits. -/
def squares (w : ℕ) (a x y : ℤ) : ℕ × ℕ :=
  let aa := Bit.mul w a.natAbs a.natAbs
  let xx := Bit.mul w x.natAbs x.natAbs
  let yy := Bit.mul w y.natAbs y.natAbs
  let t := Bit.add (2*w) aa.1 xx.1
  let s := Bit.add (2*w+1) t.1 yy.1
  (s.1, aa.2 + xx.2 + yy.2 + t.2 + s.2 + 64*(w+1))

theorem squares_spec (ha : a.natAbs < 2^w) (hx : x.natAbs < 2^w)
    (hy : y.natAbs < 2^w) :
    (squares w a x y).1 = (a*a + x*x + y*y).toNat ∧
    (a*a + x*x + y*y).toNat < 2^(2*w+2) ∧
    (squares w a x y).2 ≤ 1024*(w+1)^2 := by
  obtain ⟨h₁,k₁⟩ := Bit.mul_spec ha ha
  obtain ⟨h₂,k₂⟩ := Bit.mul_spec hx hx
  obtain ⟨h₃,k₃⟩ := Bit.mul_spec hy hy
  have hu := square_size ha
  have hv := square_size hx
  have hz := square_size hy
  have ht : a.natAbs*a.natAbs + x.natAbs*x.natAbs < 2^(2*w+1) := by
    rw [pow_succ]
    omega
  obtain ⟨h₄,k₄⟩ := Bit.add_spec hu hv
  obtain ⟨h₅,k₅⟩ := Bit.add_spec ht
    (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [squares,h₁,h₂,h₃,h₄,h₅,sum_squares]
  refine ⟨trivial, ?_, by nlinarith only [k₁,k₂,k₃,k₄,k₅]⟩
  rw [pow_succ,pow_succ]
  omega

theorem diff_size {u v : ℤ} (hu : u.natAbs < 2^w) (hv : v.natAbs < 2^w) :
    (u-v).natAbs < 2^(w+1) := by
  rw [sub_eq_add_neg]
  exact add_size hu (by rwa [Int.natAbs_neg])

/-- The three coordinates of the radicand are a-b, 2x and 2y. -/
def radBits (b : ℕ) (H : Code) : ℕ × ℕ :=
  let t := Bit.isub (b+2) H.a H.b
  let u := Bit.iadd (b+2) H.x H.x
  let v := Bit.iadd (b+2) H.y H.y
  let g := squares (b+3) t.1 u.1 v.1
  (g.1, t.2 + u.2 + v.2 + g.2 + 32*(b+4))

theorem radBits_spec (ha : H.a.natAbs < 2^(b+2)) (hb : H.b.natAbs < 2^(b+2))
    (hx : H.x.natAbs < 2^(b+2)) (hy : H.y.natAbs < 2^(b+2)) :
    (radBits b H).1 = H.rad ∧ H.rad < 2^(2*(b+3)+2) ∧
    (radBits b H).2 ≤ 2048*(b+4)^2 := by
  obtain ⟨h₁,k₁⟩ := Bit.isub_spec ha hb
  obtain ⟨h₂,k₂⟩ := Bit.iadd_spec hx hx
  obtain ⟨h₃,k₃⟩ := Bit.iadd_spec hy hy
  obtain ⟨h₄,hg,k₄⟩ := squares_spec (diff_size ha hb) (add_size hx hx) (add_size hy hy)
  have he : H.rad = ((H.a-H.b)*(H.a-H.b) + (H.x+H.x)*(H.x+H.x) +
        (H.y+H.y)*(H.y+H.y)).toNat := by
    unfold Code.rad
    congr 1
    ring
  simp only [radBits,h₁,h₂,h₃,h₄,he]
  exact ⟨trivial,hg,by nlinarith only [k₁,k₂,k₃,k₄]⟩

/-- Keep the integer square root and use signed Euclidean division.
In particular a negative odd numerator rounds towards minus infinity. -/
def spectrumBits (b : ℕ) (H : Code) (g : ℕ) : (ℤ × ℤ) × ℕ :=
  let h := Bit.sqrt (2*(b+3)+2) g
  let t := Bit.iadd (b+2) H.a H.b
  let p := Bit.iadd (b+4) t.1 h.1
  let m := Bit.isub (b+4) t.1 h.1
  let hi := Bit.ediv (b+5) p.1 2
  let lo := Bit.ediv (b+5) m.1 2
  ((hi.1,lo.1),h.2 + t.2 + p.2 + m.2 + hi.2 + lo.2 + 64*(b+6))

theorem spectrumBits_spec (ha : H.a.natAbs < 2^(b+2)) (hb : H.b.natAbs < 2^(b+2))
    (hg : H.rad < 2^(2*(b+3)+2)) :
    (spectrumBits b H H.rad).1 = (H.high,H.low) ∧
    (spectrumBits b H H.rad).2 ≤ 16384*(b+6)^2 := by
  have ht := widen (add_size ha hb) (show b+2+1 ≤ b+4 by omega)
  have hs : (Nat.sqrt H.rad : ℤ).natAbs < 2^(b+4) := by
    rw [Int.natAbs_natCast,Nat.sqrt_lt',← pow_mul,show (b+4)*2 = 2*(b+3)+2 by omega]
    exact hg
  have hd := widen (by decide : (2:ℤ).natAbs < 2^2) (show 2 ≤ b+5 by omega)
  obtain ⟨h₁,k₁⟩ := Bit.sqrt_spec hg
  obtain ⟨h₂,k₂⟩ := Bit.iadd_spec ha hb
  obtain ⟨h₃,k₃⟩ := Bit.iadd_spec ht hs
  obtain ⟨h₄,k₄⟩ := Bit.isub_spec ht hs
  obtain ⟨h₅,k₅⟩ := Bit.ediv_all_spec (add_size ht hs) hd
  obtain ⟨h₆,k₆⟩ := Bit.ediv_all_spec (diff_size ht hs) hd
  simp only [spectrumBits,h₁,h₂,h₃,h₄,h₅,h₆]
  exact ⟨rfl,by nlinarith only [k₁,k₂,k₃,k₄,k₅,k₆]⟩

end Paper.EffectMachine
