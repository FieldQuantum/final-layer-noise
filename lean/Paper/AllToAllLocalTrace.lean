import Paper.AllToAllTrace

/-! # Two-qubit traces for the swap update

The actual Haar twirl is proved against arbitrary additive tests in
FinalLayer.GateUpdate. This file verifies the trace equations from S8
and their unique solution for either single-wire interchange. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer
noncomputable section

theorem copySwap_involutive (D : Type) [DecidableEq D] [Fintype D] :
    copySwap D * copySwap D = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [copySwap,Matrix.of_apply,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq',
    Prod.swap_swap,Matrix.one_apply]

theorem swap_other (b : Bool) : copySwap EdgeSpace * wireSwap b = wireSwap (!b) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [wireSwap,copySwap,Matrix.of_apply,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq']
  cases b <;> rfl

theorem local_trace_one : (1 : Mat PairCopies).trace = 16 := by
  simp [PairCopies,EdgeSpace,Qubit]

theorem local_trace_both : (copySwap EdgeSpace).trace = 4 := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  norm_num [copySwap]

theorem local_trace_wire (b : Bool) : (wireSwap b).trace = 8 := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  have h₁ : (0 : EdgeSpace) ≠ (0,1) := by decide
  have h₂ : (0 : EdgeSpace) ≠ (1,0) := by decide
  cases b <;> norm_num [wireSwap,swapIndex,h₁,h₂]

theorem local_trace_coefficients (b : Bool) (x y : ℂ)
    (ht : (x • (1 : Mat PairCopies) + y • copySwap EdgeSpace).trace = (wireSwap b).trace)
    (hs : (copySwap EdgeSpace * (x • (1 : Mat PairCopies) + y • copySwap EdgeSpace)).trace =
      (copySwap EdgeSpace * wireSwap b).trace) :
    x = 2/5 ∧ y = 2/5 := by
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,local_trace_one,
    local_trace_both,local_trace_wire,smul_eq_mul,smul_eq_mul] at ht
  rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,copySwap_involutive,swap_other,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,local_trace_both,
    local_trace_one,local_trace_wire,smul_eq_mul,smul_eq_mul] at hs
  constructor
  · linear_combination (1/15)*ht - (1/60)*hs
  · linear_combination (1/15)*hs - (1/60)*ht

end
end Paper.AllToAll
