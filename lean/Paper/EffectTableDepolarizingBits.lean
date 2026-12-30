import Paper.EffectTableDepolarizingData
import Paper.EffectMachineSpectrum

/-!
# Charged integer arithmetic for the depolarizing effect

The two multipliers are shared by all four components. A common dyadic
exponent eliminates division in the effect arithmetic. Signed subtraction,
multiplication and addition run on the bounded digit routines, including
zero, negative and out-of-range approximations to the rate.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open Paper.TensorCost Paper.EffectPrecision
open Paper.PivotApprox (widen add_size)
open Paper.EffectMachine (diff_size)

variable {w p k : ℕ} {g a b c d x y : ℤ}

private theorem product_size (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w) :
    (a*b).natAbs < 2^(2*w) := by
  rw [Int.natAbs_mul,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- Compute both scalar coefficients from the same rate word. -/
def coefficientBits (w p : ℕ) (g : ℤ) : (ℤ × ℤ) × ℕ :=
  let D := OracleInput.twoPower w p
  let h := Bit.isub w D.1 g
  let m := Bit.iadd (w+1) h.1 h.1
  let t := Bit.imul w g D.1
  let s := Bit.imul (2*w) t.1 D.1
  ((m.1,s.1), D.2+h.2+m.2+t.2+s.2 + 64*(w+1))

theorem coefficientBits_spec (hp : p < w) (hg : g.natAbs < 2^w) :
    (coefficientBits w p g).1 = coefficients p g ∧
    (coefficients p g).1.natAbs < 2^(w+2) ∧
    (coefficients p g).2.natAbs < 2^(4*w) ∧
    (coefficientBits w p g).2 ≤ 8192*(w+1)^2 := by
  have hd : ((2:ℤ)^p).natAbs < 2^w := by
    rw [Int.natAbs_pow]
    exact Nat.pow_lt_pow_right (by decide) hp
  have hu := diff_size hd hg
  have hv := product_size hg hd
  have hd' := widen hd (show w ≤ 2*w by omega)
  obtain ⟨e₁,k₁⟩ := OracleInput.twoPower_spec hp
  obtain ⟨e₂,k₂⟩ := Bit.isub_spec hd hg
  obtain ⟨e₃,k₃⟩ := Bit.iadd_spec hu hu
  obtain ⟨e₄,k₄⟩ := Bit.imul_spec hg hd
  obtain ⟨e₅,k₅⟩ := Bit.imul_spec hv hd'
  have hs := product_size hv hd'
  rw [show 2*(2*w) = 4*w by omega] at hs
  simp only [coefficientBits,coefficients,e₁,e₂,e₃,e₄,e₅,two_mul ((2:ℤ)^p-g)]
  exact ⟨trivial, add_size hu hu,hs,by nlinarith only [k₁,k₂,k₃,k₄,k₅]⟩

def dotBits (w : ℕ) (a b c d : ℤ) : ℤ × ℕ :=
  let ac := Bit.imul w a c
  let bd := Bit.imul w b d
  let s := Bit.iadd (2*w) ac.1 bd.1
  (s.1, ac.2+bd.2+s.2+64*(w+1))

theorem dotBits_spec (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w)
    (hc : c.natAbs < 2^w) (hd : d.natAbs < 2^w) :
    (dotBits w a b c d).1 = a*c+b*d ∧
    (a*c+b*d).natAbs < 2^(2*w+1) ∧
    (dotBits w a b c d).2 ≤ 4096*(w+1)^2 := by
  have hx := product_size ha hc
  have hy := product_size hb hd
  obtain ⟨e₁,k₁⟩ := Bit.imul_spec ha hc
  obtain ⟨e₂,k₂⟩ := Bit.imul_spec hb hd
  obtain ⟨e₃,k₃⟩ := Bit.iadd_spec hx hy
  simp only [dotBits,e₁,e₂,e₃]
  exact ⟨trivial,add_size hx hy,by nlinarith only [k₁,k₂,k₃]⟩

/-- The last addition inserts the scalar term on a diagonal only. -/
def numeratorBits (w : ℕ) (diag : Bool) (x y a b c d : ℤ) : ℤ × ℕ :=
  let q := dotBits w a b c d
  let r := Bit.imul (2*w+2) x q.1
  let s := Bit.iadd (4*w+4) r.1 (if diag then y else 0)
  (s.1, q.2 + r.2 + s.2 + 128*(w+1))

theorem numeratorBits_spec (diag : Bool) (hx : x.natAbs < 2^(w+2)) (hy : y.natAbs < 2^(4*w))
    (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w)
    (hc : c.natAbs < 2^w) (hd : d.natAbs < 2^w) :
    (numeratorBits w diag x y a b c d).1 = numerator diag x y a b c d ∧
    (numerator diag x y a b c d).natAbs < 2^(4*w+5) ∧
    (numeratorBits w diag x y a b c d).2 ≤ 16384*(w+2)^2 := by
  obtain ⟨e₁,hq,k₁⟩ := dotBits_spec ha hb hc hd
  have hx' := widen hx (show w+2 ≤ 2*w+2 by omega)
  have hq' := widen hq (show 2*w+1 ≤ 2*w+2 by omega)
  have hr := product_size hx' hq'
  rw [show 2*(2*w+2) = 4*w+4 by omega] at hr
  have hs : (if diag then y else 0).natAbs < 2^(4*w+4) := by
    split
    · exact widen hy (by omega)
    · simp
  obtain ⟨e₂,k₂⟩ := Bit.imul_spec hx' hq'
  obtain ⟨e₃,k₃⟩ := Bit.iadd_spec hr hs
  simp only [numeratorBits,numerator,e₁,e₂,e₃]
  exact ⟨trivial, add_size hr hs,by nlinarith only [k₁,k₂,k₃]⟩

end Paper.EffectTableDepolarizing
