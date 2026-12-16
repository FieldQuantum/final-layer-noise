import FinalLayer.Haar

/-! An actual swap of either wire between copies. Its Haar average has
two positive coefficients 2/5, so an unlike update pays a mass factor 4/5. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


abbrev PairCopies := EdgeSpace × EdgeSpace

def swapIndex (left : Bool) (x : PairCopies) : PairCopies :=
  if left then ((x.2.1,x.1.2),(x.1.1,x.2.2)) else ((x.1.1,x.2.2),(x.2.1,x.1.2))

def wireSwap (left : Bool) : Mat PairCopies :=
  Matrix.of fun x y => if x = swapIndex left y then 1 else 0

def onWire (left : Bool) (a : PLabel) : PairLabel :=
  if left then (a,0) else (0,a)

theorem wire_frame (left : Bool) :
    (∑ p, pauli2 (onWire left p) ⊗ₖ pauli2 (onWire left p)) = (2:ℕ) • wireSwap left := by
  ext ⟨⟨i,i'⟩,⟨k,k'⟩⟩ ⟨⟨j,j'⟩,⟨l,l'⟩⟩
  rw [Matrix.sum_apply]
  have h (a b c d : ℂ) : a * b * (c * d) = a * c * (b * d) := by ring
  have hL (a : PLabel) := h (pauli a i j) ((1 : Mat Qubit) i' j')
    (pauli a k l) ((1 : Mat Qubit) k' l')
  have hR (a : PLabel) := h ((1 : Mat Qubit) i j) (pauli a i' j')
    ((1 : Mat Qubit) k l) (pauli a k' l')
  cases left <;>
    simp only [pauli2, onWire, Bool.false_eq_true, ↓reduceIte, Matrix.kronecker_apply,
      pauli_zero,hL,hR,← Finset.mul_sum,← Finset.sum_mul,pauli_entries] <;>
    simp only [Matrix.one_apply,
      wireSwap,Matrix.smul_apply,Matrix.of_apply,swapIndex,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] <;>
    split_ifs <;> norm_num <;> tauto

theorem double_wire (x : PairCopies) :
    swapIndex true (swapIndex false x) = x.swap := rfl

theorem full_wire_swap : wireSwap true * wireSwap false = copySwap EdgeSpace := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [wireSwap,Matrix.of_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' _ (swapIndex false y),double_wire]
  simp [copySwap]

variable [MeasurableSpace (Gate EdgeSpace)] [MeasurableMul₂ (Gate EdgeSpace)]
    {μ : Measure (Gate EdgeSpace)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem haar_swap_update (F : MatrixTest EdgeSpace)
    (hi : ∀ p, Integrable (probe F (pauli2 p)) μ) (left : Bool) :
    (∫ U, F (rotateCopies U (wireSwap left)) ∂μ) =
      (2/5:ℝ) * (F 1 + F (copySwap EdgeSpace)) := by
  have hsum (U : Gate EdgeSpace) :
      (∑ a, probe F (pauli2 (onWire left a)) U) =
      2 * F (rotateCopies U (wireSwap left)) := by
    simp only [probe,← map_sum,← copies_sum,wire_frame,copies_nsmul,map_nsmul]
    norm_num
  have hzero : (∫ U, probe F (pauli2 (onWire left 0)) U ∂μ) = F 1 := by
    have h : onWire left 0 = (0,0) := by cases left <;> rfl
    simp only [h,probe,pauli2_zero,one_kronecker_one,copies_one]
    simp
  have h := integral_finset_sum (μ := μ) univ
    (f := fun a => probe F (pauli2 (onWire left a))) (fun a _ => hi _)
  dsimp only at h
  simp_rw [hsum] at h
  rw [integral_const_mul,Fin.sum_univ_four,hzero,
    haar_pair F hi _ (show onWire left 1 ≠ (0,0) by cases left <;> decide),
    haar_pair F hi _ (show onWire left 2 ≠ (0,0) by cases left <;> decide),
    haar_pair F hi _ (show onWire left 3 ≠ (0,0) by cases left <;> decide)] at h
  linarith

omit [MeasurableMul₂ (Gate EdgeSpace)] [μ.IsMulLeftInvariant] in
theorem haar_same_update (F : MatrixTest EdgeSpace) :
    (∫ U, F (rotateCopies U 1) ∂μ) = F 1 ∧
    (∫ U, F (rotateCopies U (wireSwap true * wireSwap false)) ∂μ) =
      F (copySwap EdgeSpace) := by
  simp [copies_one,full_wire_swap,copies_swap]

end
end FinalLayer
