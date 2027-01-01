import Paper.EffectRaw
import Paper.EffectTableProjector
import Paper.BasisTraceDepolarizing

/-!
# Depolarizing readout from a rate and a measurement basis

Only the top row of the two-by-two basis change is required. Five dyadic
inputs supply the rate and the two complex row entries. They are rounded
onto a common grid before the polynomial for the effect is evaluated.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open FinalLayer (Gate Qubit)
open Paper.Circuit Paper.ChannelsConcrete
open Paper.BasisTrace Paper.EffectPrecision Paper.OracleInput

abbrev RawBasis := Qubit → Dyad × Dyad

def BasisAnswers (p : ℕ) (V : Gate Qubit) (v : RawBasis) : Prop :=
  ∀ j, Valid p (V.val 0 j).re (v j).1 ∧ Valid p (V.val 0 j).im (v j).2

def BasisEncodes (A : ℕ) (v : RawBasis) : Prop :=
  ∀ j, Encoded A (v j).1 ∧ Encoded A (v j).2

/-- Four guard digits in the internal grid and one for rounding the
incoming dyads. -/
def request (k : ℕ) := k+5

/-- Signed words with headroom for the three products and final carry. -/
def outputWidth (k : ℕ) := 4*(k+6)+5

def coefficients (p : ℕ) (g : ℤ) : ℤ × ℤ :=
  (2*(2^p-g),g*2^p*2^p)

def numerator (diag : Bool) (m s a b c d : ℤ) : ℤ :=
  m*(a*c+b*d) + (if diag then s else 0)

def coordinate (p : ℕ) (diag : Bool) (g a b c d : ℤ) : Dyad :=
  let h := coefficients p g
  (numerator diag h.1 h.2 a b c d, 3*p+1)

/-- For the imaginary part, conjugation of the first row entry changes
the second summand to a subtraction. -/
def assemble (p : ℕ) (g a b c d : ℤ) : RawEffect :=
  ⟨coordinate p true g a b a b,coordinate p true g c d c d,
   coordinate p false g a b c d,coordinate p false g a (-b) d c⟩

def data (k : ℕ) (g : Dyad) (v : RawBasis) : RawEffect :=
  let p := k+4
  assemble p (quantize p g) (quantize p (v 0).1) (quantize p (v 0).2)
    (quantize p (v 1).1) (quantize p (v 1).2)

noncomputable section

def affine (diag : Bool) (g a b c d : ℝ) : ℝ :=
  (1-g)*(a*c+b*d) + if diag then g/2 else 0

def scaled (p : ℕ) (z : ℤ) : ℝ := (z:ℝ)/2^p

theorem value_coordinate (p : ℕ) (diag : Bool) (g a b c d : ℤ) :
    value (coordinate p diag g a b c d) =
      affine diag (scaled p g) (scaled p a) (scaled p b) (scaled p c) (scaled p d) := by
  cases diag <;> simp only [value,coordinate,coefficients,numerator,affine,scaled,
    Bool.false_eq_true,if_false,if_true] <;> push_cast <;>
    rw [pow_succ, mul_comm 3 p, pow_mul] <;> field_simp <;> ring

theorem effect_coordinates {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    let E := effect0 (rotateChannel (depolarizingChannel γ h0 h1) V)
    let x := V.val 0 0
    let y := V.val 0 1
    (E 0 0).re = affine true γ x.re x.im x.re x.im ∧
    (E 1 1).re = affine true γ y.re y.im y.re y.im ∧
    (E 0 1).re = affine false γ x.re x.im y.re y.im ∧
    (E 0 1).im = affine false γ x.re (-x.im) y.im y.re := by
  intro E x y
  have he (i j : Qubit) :
      E i j = (1-(γ:ℂ))*(star (V.val 0 i)*V.val 0 j) +
        ((γ/2:ℝ):ℂ)*(if i = j then 1 else 0) := by
    unfold E
    rw [effect0_depolarizing,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,Matrix.one_apply,Complex.ofReal_div,Complex.ofReal_ofNat]
    exact congrArg (fun z => (1-(γ:ℂ))*z + (γ:ℂ)/2*(if i = j then 1 else 0))
      (upperProjector_apply V i j)
  simp [he,x,y,affine,Complex.mul_re,Complex.mul_im]

end
end Paper.EffectTableDepolarizing
