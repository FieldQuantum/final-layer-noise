import Paper.EmpiricalFrame

/-!
# SM S10. Single-wire Clifford generators

The Hadamard and phase matrices induce unsigned transpositions of Pauli
labels. The lift lemmas keep track of the acted-on wire in a two-site gate.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator

open FinalLayer Paper.Circuit
open scoped Kronecker
noncomputable section

private def hMat : Mat Qubit := Real.sqrt (1/2) • (pauli 1 + pauli 3)

private theorem hStar : star hMat = hMat := by
  simp [hMat, star_smul, pauli_star]

private theorem hSquare : hMat * hMat = 1 := by
  have hc : Real.sqrt (1/2) * Real.sqrt (1/2) = 1/2 :=
    Real.mul_self_sqrt (by norm_num)
  unfold hMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, add_mul, mul_add, mul_add,
    pauli_sq, pauli_sq, pauli_anti 1 3 (by decide) (by decide) (by decide), add_assoc,
    ← add_assoc (-(pauli 3 * pauli 1)), neg_add_cancel, zero_add, ← two_smul ℝ, smul_smul]
  norm_num

def H : Gate Qubit :=
  ⟨hMat, unitary.mem_iff.mpr (by rw [hStar]; exact ⟨hSquare,hSquare⟩)⟩

def S : Gate Qubit :=
  ⟨!![1,0;0,Complex.I], by
    rw [unitary.mem_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.star_apply,
        Complex.star_def, Complex.I_mul_I]⟩

def hLabel : PLabel → PLabel := ![0,3,2,1]
def sLabel : PLabel → PLabel := ![0,2,1,3]

def Single (U : Gate Qubit) (a b : PLabel) : Prop :=
  conjugate U (pauli a) = pauli b ∨ conjugate U (pauli a) = -pauli b

theorem single_H (a : PLabel) : Single H a (hLabel a) := by
  have h1 : pauli 1 * hMat = hMat * pauli 3 := by
    unfold hMat
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, pauli_sq, pauli_sq, add_comm]
  have h3 : pauli 3 * hMat = hMat * pauli 1 := by
    unfold hMat
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, pauli_sq, pauli_sq, add_comm]
  have h2 : pauli 2 * hMat = -(hMat * pauli 2) := by
    unfold hMat
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
      pauli_anti 2 1 (by decide) (by decide) (by decide),
      pauli_anti 2 3 (by decide) (by decide) (by decide), ← neg_add, smul_neg]
  simp only [Single, H, conjugate, hStar, mul_assoc]
  fin_cases a
  · left
    change hMat * (pauli 0 * hMat) = pauli 0
    rw [pauli_zero, one_mul, hSquare]
  · left
    change hMat * (pauli 1 * hMat) = pauli 3
    rw [h1, ← mul_assoc, hSquare, one_mul]
  · right
    change hMat * (pauli 2 * hMat) = -pauli 2
    rw [h2, mul_neg, ← mul_assoc, hSquare, one_mul]
  · left
    change hMat * (pauli 3 * hMat) = pauli 1
    rw [h3, ← mul_assoc, hSquare, one_mul]

theorem single_S (a : PLabel) : Single S a (sLabel a) := by
  fin_cases a
  · left
    change conjugate S (pauli 0) = pauli 0
    rw [pauli_zero, conjugate, mul_one, (unitary.mem_iff.mp S.prop).1]
  · right
    change conjugate S (pauli 1) = -pauli 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, conjugate, pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.star_def, Complex.I_mul_I]
  · left
    change conjugate S (pauli 2) = pauli 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, conjugate, pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.star_def, Complex.I_mul_I]
  · left
    change conjugate S (pauli 3) = pauli 3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, conjugate, pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.star_def, Complex.I_mul_I]

private theorem star_kron (A B : Mat Qubit) : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.star_apply, Matrix.kroneckerMap_apply, star_mul']

theorem Single.left {U : Gate Qubit} {a b : PLabel} (h : Single U a b) (c : PLabel) :
    Transports (liftLeft U) (a,c) (b,c) := by
  simp only [Transports, conjugate, liftLeft, pauli2, star_kron, star_one,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  unfold Single conjugate at h
  rcases h with h | h
  · exact Or.inl (by rw [h])
  right
  rw [h]
  ext i j
  simp [Matrix.kroneckerMap_apply]

theorem Single.right {U : Gate Qubit} {a b : PLabel} (h : Single U a b) (c : PLabel) :
    Transports (liftRight U) (c,a) (c,b) := by
  simp only [Transports, conjugate, liftRight, pauli2, star_kron, star_one,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  unfold Single conjugate at h
  rcases h with h | h
  · exact Or.inl (by rw [h])
  right
  rw [h]
  ext i j
  simp [Matrix.kroneckerMap_apply]

end
end Paper.Empirical.Binary.Generator
