import FinalLayer.Pauli

/-! Completeness for one and two qubits, and invariance of the swap
under conjugation by two equal copies of an arbitrary gate. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


variable {D : Type} [Fintype D] [DecidableEq D]

def copySwap (D : Type) [DecidableEq D] : Mat (D × D) :=
  Matrix.of fun a b => if a = b.swap then 1 else 0

theorem swap_commute (A : Mat D) :
    (A ⊗ₖ A) * copySwap D = copySwap D * (A ⊗ₖ A) := by
  have h (a b : D × D) : a = b.swap ↔ b = a.swap := by
    constructor <;> intro he <;> rw [he,Prod.swap_swap]
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [copySwap,Matrix.of_apply,h a,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' _ b.swap, Finset.sum_ite_eq' _ a.swap]
  simp only [mem_univ,↓reduceIte]
  exact mul_comm _ _

theorem pauli_entries (i j k l : Qubit) :
    ∑ p, pauli p i j * pauli p k l =
      if i = l ∧ k = j then (2:ℂ) else 0 := by
  have h₁ : pauli 1 = !![0, 1; 1, 0] := rfl
  have h₂ : pauli 2 = !![0, -Complex.I; Complex.I, 0] := rfl
  have h₃ : pauli 3 = !![1, 0; 0, -1] := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_four,pauli_zero,h₁,h₂,h₃,Matrix.one_apply,Complex.I_mul_I]

theorem single_frame :
    ∑ p, pauli p ⊗ₖ pauli p = (2:ℕ) • copySwap Qubit := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.sum_apply]
  simp [Matrix.kronecker_apply,pauli_entries,copySwap,Matrix.smul_apply,smul_ite]

theorem pair_frame :
    ∑ p, pauli2 p ⊗ₖ pauli2 p = (4:ℕ) • copySwap EdgeSpace := by
  ext ⟨⟨i,i'⟩,⟨k,k'⟩⟩ ⟨⟨j,j'⟩,⟨l,l'⟩⟩
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  have h (a b : PLabel) :
      (pauli a i j * pauli b i' j') * (pauli a k l * pauli b k' l') =
      (pauli a i j * pauli a k l) * (pauli b i' j' * pauli b k' l') := by ring
  simp only [pauli2,Matrix.kronecker_apply,h,← Finset.mul_sum,← Finset.sum_mul,pauli_entries]
  simp only [copySwap,Matrix.smul_apply,Matrix.of_apply,Prod.swap_prod_mk,Prod.mk.injEq]
  split_ifs <;> norm_num <;> tauto

def rotateCopies (U : Gate D) (A : Mat (D × D)) : Mat (D × D) :=
  (star U.val ⊗ₖ star U.val) * A * (U.val ⊗ₖ U.val)

theorem copies_tensor (U : Gate D) (P Q : Mat D) :
    rotateCopies U (P ⊗ₖ Q) = conjugate U P ⊗ₖ conjugate U Q := by
  simp only [rotateCopies,conjugate,← Matrix.mul_kronecker_mul]

theorem copies_swap (U : Gate D) : rotateCopies U (copySwap D) = copySwap D := by
  unfold rotateCopies
  rw [swap_commute,mul_assoc,← Matrix.mul_kronecker_mul,
    unitary.coe_star_mul_self,one_kronecker_one,mul_one]

theorem copies_one (U : Gate D) : rotateCopies U 1 = 1 := by
  unfold rotateCopies
  rw [mul_one,← Matrix.mul_kronecker_mul,unitary.coe_star_mul_self,one_kronecker_one]

theorem copies_sum {T : Type} (U : Gate D) (s : Finset T) (g : T → Mat (D × D)) :
    rotateCopies U (∑ t ∈ s, g t) = ∑ t ∈ s, rotateCopies U (g t) := by
  simp only [rotateCopies,Matrix.mul_sum,Matrix.sum_mul]

theorem copies_nsmul (U : Gate D) (n : ℕ) (A : Mat (D × D)) :
    rotateCopies U (n • A) = n • rotateCopies U A := by
  rw [rotateCopies,Matrix.mul_smul,Matrix.smul_mul,rotateCopies]

end
end FinalLayer
