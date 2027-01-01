import Paper.EffectTableDepolarizingError
import Paper.EffectTableDepolarizingBits

/-!
# A binary effect oracle from the basis and noise rate

The dyadic adapter is used even when the supplied exponents are large.
The five input service charges include the oracle calls. A single output
exponent is shared by all four real components of the effect.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open FinalLayer (Gate Qubit)
open Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.EffectPrecision Paper.OracleInput Paper.TensorCost

variable {k A : ℕ} {g a b c d : ℤ}

/-- The denominator is twice the cube of the common grid denominator. -/
def exponentBits (p : ℕ) : ℕ × ℕ :=
  let u := Bit.add (p+2) p p
  let v := Bit.add (p+3) u.1 p
  let t := Bit.add (p+4) v.1 1
  (t.1,u.2+v.2+t.2)

theorem exponentBits_spec (p : ℕ) :
    (exponentBits p).1 = 3*p+1 ∧ (exponentBits p).2 ≤ 128*(p+5) := by
  have ht : p < (2:ℕ)^(p+2) := lt_trans (by omega) (Nat.lt_two_pow_self (n := p+2))
  have hu : p+p < (2:ℕ)^(p+3) := by rw [pow_succ]; omega
  have hv : p+p+p < (2:ℕ)^(p+4) := by rw [pow_succ,pow_succ]; omega
  obtain ⟨e₁,k₁⟩ := Bit.add_spec ht ht
  obtain ⟨e₂,k₂⟩ := Bit.add_spec hu (show p < (2:ℕ)^(p+3) by omega)
  obtain ⟨e₃,k₃⟩ := Bit.add_spec hv (by
    exact Nat.one_lt_two_pow (by omega) : 1 < (2:ℕ)^(p+4))
  simp only [exponentBits,e₁,e₂,e₃]
  exact ⟨by omega,by omega⟩

def assembleBits (p : ℕ) (g a b c d : ℤ) : RawEffect × ℕ :=
  let w := p+2
  let e := exponentBits p
  let h := coefficientBits w p g
  let tl := numeratorBits w true h.1.1 h.1.2 a b a b
  let br := numeratorBits w true h.1.1 h.1.2 c d c d
  let re := numeratorBits w false h.1.1 h.1.2 a b c d
  let im := numeratorBits w false h.1.1 h.1.2 a (-b) d c
  (⟨(tl.1,e.1),(br.1,e.1),(re.1,e.1),(im.1,e.1)⟩,
   e.2+h.2+tl.2+br.2+re.2+im.2+256*(p+5))

private theorem encoded_coordinate {p : ℕ} {diag : Bool}
    (h : (numerator diag (coefficients p g).1 (coefficients p g).2 a b c d).natAbs <
      2^(4*(p+2)+5)) : Encoded (4*(p+2)+5) (coordinate p diag g a b c d) :=
  ⟨h,show 3*p+1 < (2:ℕ)^(4*(p+2)+5) from
    lt_trans (by omega) (Nat.lt_two_pow_self (n := 4*(p+2)+5))⟩

theorem assembleBits_spec {p : ℕ} (hg : g.natAbs < 2^(p+2)) (ha : a.natAbs < 2^(p+2))
    (hb : b.natAbs < 2^(p+2)) (hc : c.natAbs < 2^(p+2)) (hd : d.natAbs < 2^(p+2)) :
    (assembleBits p g a b c d).1 = assemble p g a b c d ∧
    RawEffect.Encodes (4*(p+2)+5) (assemble p g a b c d) ∧
    (assembleBits p g a b c d).2 ≤ 131072*(p+5)^2 := by
  obtain ⟨ee,ke⟩ := exponentBits_spec p
  obtain ⟨e₀,hx,hy,k₀⟩ := coefficientBits_spec (show p < p+2 by omega) hg
  obtain ⟨e₁,h₁,k₁⟩ := numeratorBits_spec true hx hy ha hb ha hb
  obtain ⟨e₂,h₂,k₂⟩ := numeratorBits_spec true hx hy hc hd hc hd
  obtain ⟨e₃,h₃,k₃⟩ := numeratorBits_spec false hx hy ha hb hc hd
  obtain ⟨e₄,h₄,k₄⟩ := numeratorBits_spec false hx hy ha
    (show (-b).natAbs < 2^(p+2) by rwa [Int.natAbs_neg]) hd hc
  simp only [assembleBits,ee,e₀,e₁,e₂,e₃,e₄]
  refine ⟨rfl,⟨encoded_coordinate h₁,encoded_coordinate h₂,
    encoded_coordinate h₃,encoded_coordinate h₄⟩,?_⟩
  nlinarith only [ke,k₀,k₁,k₂,k₃,k₄]

/-- A is a common service and binary length bound for every component. -/
def read (A k : ℕ) (q : Dyad) (v : RawBasis) : RawEffect × ℕ :=
  let p := k+4
  let g := adapt A p q
  let a := adapt A p (v 0).1
  let b := adapt A p (v 0).2
  let c := adapt A p (v 1).1
  let d := adapt A p (v 1).2
  let h := assembleBits p g.1 a.1 b.1 c.1 d.1
  (h.1,(A+g.2)+(A+a.2)+(A+b.2)+(A+c.2)+(A+d.2)+h.2)

def budget (A k : ℕ) : ℕ := 5*(A+adaptCost A (k+4)) + 131072*(k+9)^2

variable {γ : ℝ} {V : Gate Qubit} {q : Dyad} {v : RawBasis}

private theorem quantized_size {x : Dyad} {u : ℝ} (h : Valid (request k) u x)
    (hu : |u| ≤ 1) : (quantize (k+4) x).natAbs < 2^(k+4+2) :=
  Code.bound_word (hu.trans (by norm_num)) (Valid.quantized (p := k+4) h)

theorem read_eq (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hg : Valid (request k) γ q) (hv : BasisAnswers (request k) V v)
    (eg : Encoded A q) (ev : BasisEncodes A v) :
    (read A k q v).1 = data k q v ∧
    RawEffect.Encodes (outputWidth k) (data k q v) ∧
    (read A k q v).2 ≤ budget A k := by
  obtain ⟨e₀,k₀⟩ := adapt_spec eg (k+4)
  obtain ⟨e₁,k₁⟩ := adapt_spec (ev 0).1 (k+4)
  obtain ⟨e₂,k₂⟩ := adapt_spec (ev 0).2 (k+4)
  obtain ⟨e₃,k₃⟩ := adapt_spec (ev 1).1 (k+4)
  obtain ⟨e₄,k₄⟩ := adapt_spec (ev 1).2 (k+4)
  obtain ⟨ha,hb⟩ := component_approx hv 0
  obtain ⟨hc,hd⟩ := component_approx hv 1
  obtain ⟨eh,hh,kh⟩ := assembleBits_spec
    (quantized_size hg (by rwa [abs_of_nonneg h0]))
    (quantized_size (hv 0).1 ha.small) (quantized_size (hv 0).2 hb.small)
    (quantized_size (hv 1).1 hc.small) (quantized_size (hv 1).2 hd.small)
  rw [show k+4+5 = k+9 by omega] at kh
  simp only [read,e₀,e₁,e₂,e₃,e₄,eh]
  exact ⟨rfl,hh,by unfold budget; omega⟩

/-- An effect reply at any requested accuracy, including zero or full
depolarization. No query for the rotated effect itself is needed. -/
theorem read_spec (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hg : Valid (request k) γ q) (hv : BasisAnswers (request k) V v)
    (eg : Encoded A q) (ev : BasisEncodes A v) :
    RawEffect.Answers k (rotateChannel (depolarizingChannel γ h0 h1) V) (read A k q v).1 ∧
    RawEffect.Encodes (outputWidth k) (read A k q v).1 ∧
    (read A k q v).2 ≤ budget A k := by
  obtain ⟨he,hh,hc⟩ := read_eq h0 h1 hg hv eg ev
  rw [he]
  exact ⟨data_answers h0 h1 hg hv,hh,hc⟩

end Paper.EffectTableDepolarizing
