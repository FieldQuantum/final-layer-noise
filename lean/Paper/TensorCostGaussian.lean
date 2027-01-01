import Paper.TensorCostSigned
import Paper.TensorCostPath
import Paper.TensorCostBudget
import Paper.IntegerSearch

/-! Implement one Gaussian word operation by signed ripple operations. Inputs
have at most w digits per magnitude. Each individual product is allowed 2w
digits before the real subtraction and the imaginary addition. -/
set_option autoImplicit false
namespace Paper.TensorCost.Bit

variable {w : ℕ} {a b : GaussianInt}

def gadd (w : ℕ) (a b : GaussianInt) : GaussianInt × ℕ :=
  let x := iadd w a.re b.re
  let y := iadd w a.im b.im
  (⟨x.1,y.1⟩, x.2 + y.2 + 8*(w+1))

theorem gadd_spec (ha : mag a < 2^w) (hb : mag b < 2^w) :
    (gadd w a b).1 = a+b ∧ (gadd w a b).2 ≤ opCost w := by
  obtain ⟨har, hai⟩ := max_lt_iff.mp ha
  obtain ⟨hbr, hbi⟩ := max_lt_iff.mp hb
  obtain ⟨hx,hcx⟩ := iadd_spec har hbr
  obtain ⟨hy,hcy⟩ := iadd_spec hai hbi
  simp only [gadd, hx, hy, opCost]
  exact ⟨rfl, by nlinarith only [hcx, hcy]⟩

def gmul (w : ℕ) (a b : GaussianInt) : GaussianInt × ℕ :=
  let ac := imul w a.re b.re
  let bd := imul w a.im b.im
  let ad := imul w a.re b.im
  let bc := imul w a.im b.re
  let x := isub (2*w) ac.1 bd.1
  let y := iadd (2*w) ad.1 bc.1
  (⟨x.1,y.1⟩, ac.2 + bd.2 + ad.2 + bc.2 + x.2 + y.2 + 32*(w+1))

theorem gmul_spec (ha : mag a < 2^w) (hb : mag b < 2^w) :
    (gmul w a b).1 = a*b ∧ (gmul w a b).2 ≤ opCost w := by
  obtain ⟨har, hai⟩ := max_lt_iff.mp ha
  obtain ⟨hbr, hbi⟩ := max_lt_iff.mp hb
  obtain ⟨hac,hcac⟩ := imul_spec har hbr
  obtain ⟨hbd,hcbd⟩ := imul_spec hai hbi
  obtain ⟨had,hcad⟩ := imul_spec har hbi
  obtain ⟨hbc,hcbc⟩ := imul_spec hai hbr
  obtain ⟨hx,hcx⟩ := isub_spec (imul_size har hbr) (imul_size hai hbi)
  obtain ⟨hy,hcy⟩ := iadd_spec (imul_size har hbi) (imul_size hai hbr)
  constructor
  · simp only [gmul, hx, hy]
    rw [hac, hbd, had, hbc]
    apply Zsqrtd.ext
    · simp [sub_eq_add_neg]
    · rfl
  · simp only [gmul, opCost]
    nlinarith only [hcac, hcbd, hcad, hcbc, hcx, hcy]

def gstar (w : ℕ) (a : GaussianInt) : GaussianInt × ℕ :=
  (⟨a.re,-a.im⟩, 8*(w+1))

theorem gstar_spec (w : ℕ) (a : GaussianInt) :
    (gstar w a).1 = star a ∧ (gstar w a).2 ≤ opCost w :=
  ⟨rfl, show 8*(w+1) ≤ 16384*(w+1)^2 by nlinarith⟩

end Paper.TensorCost.Bit
