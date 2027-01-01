import Paper.AllToAllOrthogonal

/-! # The swap expansion as an equality of two-copy density matrices

The single-copy Pauli reconstruction follows from the full-register
swap identity. After taking the gate expectation only equal word pairs
survive. The subset swap identity converts that diagonal sum to the
density matrix in the manuscript. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.SpecialUnitary
noncomputable section

section Reconstruction
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Density operator of the pure circuit state in the computational basis. -/
def density (ψ : State V) : Mat (Config V) :=
  Matrix.of fun x y => ψ x * star (ψ y)

/-- Matrix of the interchange between the two copies on the sites in H. -/
def partialSwap (H : Finset V) : Mat (TwoStrings V) :=
  Matrix.of fun u v => if v = exchangeSites H u then 1 else 0

theorem complete_pauli (a b x y : Config V) :
    (∑ p : Word V, (1/2 : ℂ)^Fintype.card V * (stringEntry p a b * stringEntry p x y)) =
      if b = x ∧ y = a then 1 else 0 := by
  have h : exchangeSites univ (a,x) = (x,a) := by
    ext i <;> simp [exchangeSites,patched]
  simpa only [swapCoeff,mem_univ,implies_true,forall_const,if_true,card_univ,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    h,Prod.mk.injEq] using swap_entries univ a b x y

theorem density_pauli (ψ : State V) (x y : Config V) :
    density ψ x y =
      (1/2 : ℂ)^Fintype.card V * ∑ p : Word V, (moment ψ p : ℂ) * stringEntry p x y := by
  have h (p : Word V) :
      (moment ψ p : ℂ) = ∑ a, ∑ b, star (ψ a) * ψ b * stringEntry p a b := by
    unfold moment
    rw [← form_real]
    simp only [form,reduced,pure,Matrix.of_apply,Fintype.sum_unique,Complex.ofReal_one,mul_one]
  have he (p : Word V) (a b : Config V) :
      (1/2 : ℂ)^Fintype.card V * (star (ψ a) * ψ b * stringEntry p a b * stringEntry p x y) =
      star (ψ a) * ψ b * ((1/2 : ℂ)^Fintype.card V *
        (stringEntry p a b * stringEntry p x y)) := by ring
  simp_rw [h,sum_mul,mul_sum,he]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    ext a
    rw [sum_comm]
    arg 2
    ext b
    rw [← mul_sum,complete_pauli]
  simp [density,ite_and,mul_ite,mul_comm]

theorem density_two (ψ : State V) (u v : TwoStrings V) :
    tensorEntry (density ψ) u v =
      (1/4 : ℂ)^Fintype.card V * ∑ p : Word V, ∑ q : Word V,
        ((moment ψ p * moment ψ q : ℝ) : ℂ) *
          (stringEntry p u.1 v.1 * stringEntry q u.2 v.2) := by
  rw [tensorEntry,density_pauli,density_pauli,mul_mul_mul_comm,← mul_pow,
    show (1/2 : ℂ) * (1/2) = 1/4 by norm_num,sum_mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  exact sum_congr rfl fun q _ => by rw [Complex.ofReal_mul,mul_mul_mul_comm]

theorem diagonal_swap (a : Finset V → ℝ) (u v : TwoStrings V) :
    (∑ p : Word V, (expand a p : ℂ) * (stringEntry p u.1 v.1 * stringEntry p u.2 v.2)) =
      ∑ H, (a H : ℂ) * partialSwap H u v := by
  simp only [expand,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  rw [← mul_sum,swap_entries]
  rfl

/-- Density reconstruction for any family with integrable mixed moments. -/
theorem density_of_mixed {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (ψ : Ω → State V) (a : Finset V → ℝ)
    (hi : ∀ p q, Integrable (fun ω => moment (ψ ω) p * moment (ψ ω) q) μ)
    (hm : ∀ p q, (∫ ω, moment (ψ ω) p * moment (ψ ω) q ∂μ) =
      if p = q then expand a p else 0) (u v : TwoStrings V) :
    (∫ ω, tensorEntry (density (ψ ω)) u v ∂μ) =
      (1/4 : ℂ)^Fintype.card V * ∑ H, (a H : ℂ) * partialSwap H u v := by
  simp_rw [density_two]
  rw [integral_const_mul,← diagonal_swap]
  congr 1
  rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ =>
    (hi p q).ofReal.mul_const _]
  apply sum_congr rfl
  intro p _
  rw [integral_finset_sum _ fun q _ => (hi p q).ofReal.mul_const _]
  simp_rw [integral_mul_const,integral_complex_ofReal,hm]
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]

end Reconstruction

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

/-- Mixed-moment integral at fixed schedule as a matrix entry. -/
theorem schedule_density (hd : 0 < d) (σ : Schedule V d) (u v : TwoStrings V) :
    (∫ U, tensorEntry (density (state (edges σ) (embed U))) u v
      ∂productHaar (Fin (edges σ).length)) =
    (1/4 : ℂ)^Fintype.card V * ∑ H, (coeffs (edges σ) H : ℂ) * partialSwap H u v :=
  density_of_mixed _ _ (fun p q =>
    expectation_integrable ((continuous_moment p).mul (continuous_moment q)) σ)
    (schedule_mixed hd σ) u v

/-- Entrywise expectation over uniform matchings and independent SU(4) gates. -/
def secondMoment (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) : Mat (TwoStrings V) :=
  Matrix.of fun u v => (Fintype.card (Schedule V d) : ℂ)⁻¹ *
    ∑ σ : Schedule V d, ∫ U, tensorEntry (density (state (edges σ) (embed U))) u v
      ∂productHaar (Fin (edges σ).length)

/-- S8 swap expansion on the exact zero-input circuit, at every positive depth.
All axes, including the off-diagonal entries, are retained. -/
theorem secondMoment_eq (V : Type) [LinearOrder V] [Fintype V] (hd : 0 < d) :
    secondMoment V d = (1/4 : ℂ)^Fintype.card V •
      ∑ H : Finset V, (weights d H : ℂ) • partialSwap H := by
  ext u v
  simp only [secondMoment,Matrix.of_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    schedule_density hd]
  rw [← mul_sum,mul_left_comm]
  congr 1
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro H _
  rw [← sum_mul,← mul_assoc]
  simp only [weights,avg,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum]

end
end Paper.AllToAll
