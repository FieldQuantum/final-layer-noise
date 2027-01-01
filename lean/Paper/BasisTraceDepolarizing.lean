import Paper.BasisTraceDefs

/-!
# Basis independence of the depolarizing rate

The concrete four Pauli Kraus matrices yield the trace formula on all
complex matrices. Thus both the channel and its adjoint commute with
unitary conjugation. The last two results identify the exact rate and
replacement distribution after an arbitrary change of measurement basis.
-/

set_option autoImplicit false
namespace Paper.BasisTrace
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {γ : ℝ}

private theorem sqrt_product {x : ℝ} (h : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

private theorem pauli_sum (A : Mat Qubit) :
    pauli 1 * A * pauli 1 + pauli 2 * A * pauli 2 + pauli 3 * A * pauli 3 =
      (2 * A.trace) • (1 : Mat Qubit) - A := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The four Kraus matrices are Hermitian, so the depolarizing channel
is its own Hilbert-Schmidt adjoint. -/
theorem adjoint_depolarizing_eq_apply (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (A : Mat Qubit) :
    adjointChannel (depolarizingChannel γ h0 h1) A =
      applyChannel (depolarizingChannel γ h0 h1) A := by
  simp only [applyChannel, adjointChannel, depolarizingChannel, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, star_smul,
    Complex.star_def, Complex.conj_ofReal, pauli_star]

/-- The trace formula is valid even for unnormalized inputs. -/
theorem apply_depolarizing (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (A : Mat Qubit) :
    applyChannel (depolarizingChannel γ h0 h1) A =
      (1 - (γ : ℂ)) • A + ((γ : ℂ) / 2 * A.trace) • (1 : Mat Qubit) := by
  simp only [applyChannel, depolarizingChannel, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, star_smul,
    Complex.star_def, Complex.conj_ofReal, pauli_star, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [sqrt_product (by linarith : 0 ≤ 1 - 3 * γ / 4),
    sqrt_product (by linarith : 0 ≤ γ / 4),
    show pauli 0 = 1 by rfl, one_mul, mul_one, add_assoc, add_assoc,
    ← smul_add, ← smul_add, ← add_assoc, pauli_sum, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Unitary covariance for arbitrary physical output rotations. -/
theorem depolarizing_covariance (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : Gate Qubit) (A : Mat Qubit) :
    applyChannel (depolarizingChannel γ h0 h1) (V.val * A * star V.val) =
      V.val * applyChannel (depolarizingChannel γ h0 h1) A * star V.val := by
  rw [apply_depolarizing, apply_depolarizing, Matrix.trace_mul_cycle, V.prop.1, one_mul,
    mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    mul_one, V.prop.2]

theorem adjoint_depolarizing_conj (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : Gate Qubit) (A : Mat Qubit) :
    adjointChannel (depolarizingChannel γ h0 h1) (star V.val * A * V.val) =
      star V.val * adjointChannel (depolarizingChannel γ h0 h1) A * V.val := by
  rw [adjoint_depolarizing_eq_apply, adjoint_depolarizing_eq_apply]
  let W : Gate Qubit := ⟨star V.val, unitary.star_mem V.prop⟩
  simpa only [W, star_star] using depolarizing_covariance h0 h1 W A

/-- Measurement along V has a rank-one part of weight 1−γ and a
scalar part of weight γ/2. -/
theorem effect0_depolarizing (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    effect0 (rotateChannel (depolarizingChannel γ h0 h1) V) =
      (1 - (γ : ℂ)) • (star V.val * proj0 * V.val) + ((γ : ℂ) / 2) • (1 : Mat Qubit) := by
  rw [effect0_rotateChannel, adjoint_depolarizing_eq_apply, apply_depolarizing,
    Matrix.trace_mul_cycle, V.prop.2, one_mul,
    show proj0.trace = 1 by simp [proj0, Matrix.trace, Matrix.diag, Fin.sum_univ_two], mul_one]

private theorem trace_lam (N : QubitChannel) :
    (effect0 N).trace.re = lamHi N + lamLo N := by
  have h := eigenUnitary_diag_effect0 N
  have htr := congrArg (fun A => (Matrix.trace A).re) h
  dsimp only at htr
  rw [Matrix.trace_mul_cycle, (eigenUnitary N).prop.1, one_mul] at htr
  simpa only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.add_re, Complex.ofReal_re] using htr

private theorem trace_sq_lam (N : QubitChannel) :
    (effect0 N * effect0 N).trace.re = (lamHi N)^2 + (lamLo N)^2 := by
  have h := trace_conj_sq (eigenUnitary N) (effect0 N)
  rw [eigenUnitary_diag_effect0] at h
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq] using
    congrArg Complex.re h.symm

/-- Conjugate effects have the same ordered eigenvalue pair, including
the case of a zero gap. -/
theorem eigenvalues_of_conjugate (M N : QubitChannel) (V : Gate Qubit)
    (h : effect0 M = star V.val * effect0 N * V.val) :
    lamHi M = lamHi N ∧ lamLo M = lamLo N := by
  have he : V.val * effect0 M * star V.val = effect0 N := by
    rw [h, ← mul_assoc, ← mul_assoc, V.prop.2, one_mul, mul_assoc, V.prop.2, mul_one]
  have htr : lamHi M + lamLo M = lamHi N + lamLo N := by
    rw [← trace_lam, ← trace_lam, ← he, Matrix.trace_mul_cycle, V.prop.1, one_mul]
  have hsq : (lamHi M)^2 + (lamLo M)^2 = (lamHi N)^2 + (lamLo N)^2 := by
    rw [← trace_sq_lam, ← trace_sq_lam, ← he, trace_conj_sq]
  have hdiff : (lamHi M - lamLo M)^2 = (lamHi N - lamLo N)^2 := by
    nlinarith [congrArg (fun x : ℝ => x^2) htr]
  have hgap := (sq_eq_sq₀ (sub_nonneg.mpr (lam_bounds M).2.1)
    (sub_nonneg.mpr (lam_bounds N).2.1)).mp hdiff
  exact ⟨by linarith, by linarith⟩

theorem depolarizing_eigenvalues (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    let N := depolarizingChannel γ h0 h1
    lamHi (rotateChannel N V) = lamHi N ∧ lamLo (rotateChannel N V) = lamLo N := by
  intro N
  exact eigenvalues_of_conjugate _ _ V ((effect0_rotateChannel N V).trans
    (adjoint_depolarizing_conj h0 h1 V proj0))

/-- The minimum replacement rate is γ in every product basis. -/
theorem gammaEff_depolarizing (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    gammaEff (rotateChannel (depolarizingChannel γ h0 h1) V) = γ := by
  obtain ⟨hh, hl⟩ := depolarizing_eigenvalues h0 h1 V
  unfold gammaEff
  rw [hh, hl]
  exact (table1_depolarizing h0 h1).1

theorem fillBias_depolarizing (h0 : 0 < γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    fillBias (rotateChannel (depolarizingChannel γ h0.le h1) V) = 1/2 := by
  obtain ⟨hh, hl⟩ := depolarizing_eigenvalues h0.le h1 V
  unfold fillBias
  rw [hh, hl]
  exact (table1_depolarizing h0.le h1).2 h0

end
end Paper.BasisTrace
