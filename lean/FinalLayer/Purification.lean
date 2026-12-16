import FinalLayer.Entangled

/-! An arbitrary normalized vector on the active wires and an auxiliary
register. This register can include a purifying system and idle wires.
The signs can be any real diagonal contraction on the auxiliary basis. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


variable {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]

def reduced (ψ : Config V → A → ℂ) (z : A → ℝ) : Mat (Config V) :=
  Matrix.of fun x y => ∑ a, star (ψ x a) * ψ y a * (z a : ℂ)

def marginalNorm (ψ : Config V → A → ℂ) (x : Config V) : ℝ :=
  Real.sqrt (∑ a, ‖ψ x a‖^2)

omit [DecidableEq V] [Fintype V] in
theorem reduced_bound (ψ : Config V → A → ℂ) (z : A → ℝ)
    (hz : ∀ a, |z a| ≤ 1) (x y : Config V) :
    ‖reduced ψ z x y‖ ≤ marginalNorm ψ x * marginalNorm ψ y := by
  rw [reduced,Matrix.of_apply]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => ‖ψ x a‖) (fun a => ‖ψ y a‖))
  apply sum_le_sum
  intro a _
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (hz a)

omit [DecidableEq V] [Fintype V] in
theorem reduced_star (ψ : Config V → A → ℂ) (z : A → ℝ) (x y : Config V) :
    star (reduced ψ z x y) = reduced ψ z y x := by
  simp only [reduced,Matrix.of_apply,star_sum]
  apply sum_congr rfl
  intro a _
  rw [StarMul.star_mul,StarMul.star_mul,star_star,
    show star (z a : ℂ) = (z a : ℂ) by simp [Complex.star_def],mul_comm (z a : ℂ)]

omit [DecidableEq V] in
theorem string_star (x y : Config V) (p : Word V) :
    star (stringEntry p x y) = stringEntry p y x := by
  have h (a : PLabel) (i j : Qubit) : star (pauli a i j) = pauli a j i :=
    congrArg (fun B : Mat Qubit => B j i) (pauli_star a)
  simp only [stringEntry,star_prod,h]

theorem form_real (ψ : Config V → A → ℂ) (z : A → ℝ) (p : Word V) :
    form (reduced ψ z) p = ((form (reduced ψ z) p).re : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply]
  simp only [form,star_sum,StarMul.star_mul,string_star,reduced_star]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_comm]

theorem joint_input_swap (ψ : Config V → A → ℂ)
    (hn : ∑ x, ∑ a, ‖ψ x a‖^2 = 1) (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (S : Finset V) :
    ∑ p, swapCoeff S p * (form (reduced ψ z) p).re ^ 2 ≤ 1 := by
  refine swap_expectation (reduced ψ z) S (marginalNorm ψ) ?_ (reduced_bound ψ z hz)
    (fun p => (form (reduced ψ z) p).re) (fun p _ => form_real ψ z p)
  unfold marginalNorm
  rw [← hn]
  exact sum_congr rfl (fun x _ => Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _)))

end
end FinalLayer
