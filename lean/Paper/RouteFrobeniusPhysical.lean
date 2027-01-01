import Paper.RouteFrobenius

/-!
# From a product approximation on the qubits to the S7 display

The approximation hypothesis uses the Euclidean operator norm on the
full register. The error on the reshaped diagonal uses Mathlib's
Frobenius norm. The change of basis acts separately on each qubit.
-/
set_option autoImplicit false
namespace Paper.RouteFrobenius
open Finset Matrix Paper.Circuit Paper.WalshProduct
open FinalLayer hiding Bits
open scoped Matrix.L2OpNorm Kronecker
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ I)

def table (D : Mat (Config I)) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun x y =>
    let a := configBoolEquiv I (join e x y)
    D a a

omit [DecidableEq I] in
theorem table_rank (A : J → I → Mat Qubit) :
    (table e (∑ j, BasisTrace.tensor (A j))).rank ≤ Fintype.card J := by
  let L : Matrix (Bits m) J ℂ := of fun x j => halfDiag (fun i => e (.inl i)) (A j) x
  let R : Matrix J (Bits m) ℂ := of fun j y => halfDiag (fun i => e (.inr i)) (A j) y
  have he : table e (∑ j, BasisTrace.tensor (A j)) = L*R := by
    ext x y
    simp only [table,of_apply,Matrix.sum_apply,tensor_join,Matrix.mul_apply,L,R]
  rw [he]
  exact (rank_mul_le_left L R).trans (rank_le_card_width L)

variable (V : I → Gate Qubit) (A : J → I → Mat Qubit) {η : ℝ}

theorem entry_error
    (h : ‖BasisTrace.observable V (physicalValue e) - ∑ j, BasisTrace.tensor (A j)‖ ≤ η)
    (x y : Bits m) :
    ‖H m x y - table e (∑ j, BasisTrace.tensor (rotateFactors V (A j))) x y‖ ≤ η := by
  rw [measurement_error] at h
  let z := configBoolEquiv I (join e x y)
  have he := (entry_le_opNorm _ z z).trans h
  simpa only [z,Matrix.sub_apply,diagonal_apply_eq,Equiv.symm_apply_apply,
    physical_join,H,table,of_apply] using he

/-- The displayed two-sided Frobenius inequality and the resulting
bound on the number of complex product operators, for any wiring. -/
theorem physical
    (h : ‖BasisTrace.observable V (physicalValue e) - ∑ j, BasisTrace.tensor (A j)‖ ≤ η) :
    let T := table e (∑ j, BasisTrace.tensor (rotateFactors V (A j)))
    let r := Fintype.card J
    letI : Norm (Matrix (Bits m) (Bits m) ℂ) :=
      @NormedAddCommGroup.toNorm _ Matrix.frobeniusNormedAddCommGroup
    T.rank ≤ r ∧
      (2^m:ℝ) * (2^m - r) ≤ ‖H m - T‖^2 ∧
      ‖H m - T‖^2 ≤ ((2^m:ℝ)^2)*η^2 ∧
      (1 - η^2) * (2^m:ℝ) ≤ r := by
  intro T r
  have hr : T.rank ≤ r := table_rank e (fun j => rotateFactors V (A j))
  exact ⟨hr,bounds_count T hr (entry_error e V A h)⟩

/-- The same argument also permits arbitrary complex operators within
each half and a change of basis acting on the two halves separately. -/
theorem two_halves {U V : Matrix (Bits m) (Bits m) ℂ}
    (hU : U ∈ unitary (Matrix (Bits m) (Bits m) ℂ))
    (hV : V ∈ unitary (Matrix (Bits m) (Bits m) ℂ))
    (A B : J → Matrix (Bits m) (Bits m) ℂ)
    (h : ‖star (U ⊗ₖ V) * observable m * (U ⊗ₖ V) - ∑ j, A j ⊗ₖ B j‖ ≤ η) :
    let T := diagTable (∑ j, (U * A j * star U) ⊗ₖ (V * B j * star V))
    let r := Fintype.card J
    letI : Norm (Matrix (Bits m) (Bits m) ℂ) :=
      @NormedAddCommGroup.toNorm _ Matrix.frobeniusNormedAddCommGroup
    T.rank ≤ r ∧
      (2^m:ℝ) * (2^m - r) ≤ ‖H m - T‖^2 ∧
      ‖H m - T‖^2 ≤ ((2^m:ℝ)^2)*η^2 ∧
      (1 - η^2) * (2^m:ℝ) ≤ r := by
  intro T r
  have hr : T.rank ≤ r := diagTable_rank (fun j => U * A j * star U)
    (fun j => V * B j * star V)
  rw [rotate_error hU hV] at h
  have he := diagTable_error _ _ h
  rw [diagTable_observable] at he
  exact ⟨hr,bounds_count T hr he⟩

end
end Paper.RouteFrobenius
