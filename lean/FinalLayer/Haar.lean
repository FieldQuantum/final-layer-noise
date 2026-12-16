import FinalLayer.TensorSwap

/-! One-edge Haar twirl as an identity against any additive real test
on the doubled matrix algebra for which the matrix elements are integrable.
Tests can include the contraction with all other qubits. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


variable {D : Type} [Fintype D] [DecidableEq D]
variable [MeasurableSpace (Gate D)] [MeasurableMul₂ (Gate D)]
variable {ν : Measure (Gate D)} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
abbrev MatrixTest (D : Type) := Mat (D × D) →+ ℝ

def probe (F : MatrixTest D) (P : Mat D) (U : Gate D) :=
  F (rotateCopies U (P ⊗ₖ P))

omit [IsProbabilityMeasure ν] in
theorem haar_equal {P Q : Mat D} (F : MatrixTest D)
    (hi : Integrable (probe F P) ν) (h : related P Q) :
    (∫ U, probe F P U ∂ν) = ∫ U, probe F Q U ∂ν := by
  obtain ⟨V,rfl⟩ := h
  have hp := measurePreserving_mul_left ν V
  have he := integral_map hp.measurable.aemeasurable
    (show MeasureTheory.AEStronglyMeasurable (probe F P) (Measure.map (fun U => V*U) ν)
      by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at he
  rw [he]
  simp only [probe,copies_tensor,compose_gate]

/-- The Pauli orbit is transitive away from its identity label. Its
tensor square sums to a multiple of the swap, fixed by every gate. -/
theorem haar_frame {T : Type} [Fintype T] [DecidableEq T] (F : MatrixTest D)
    (P : T → Mat D) (o a : T) (d : ℕ) (hzero : P o = 1)
    (horbit : ∀ t, t ≠ o → related (P t) (P a))
    (hframe : ∑ t, P t ⊗ₖ P t = d • copySwap D)
    (hi : ∀ t, Integrable (probe F (P t)) ν) (p : T) (hp : p ≠ o) :
    ((Fintype.card T - 1 : ℕ) : ℝ) * (∫ U, probe F (P p) U ∂ν) =
      d * F (copySwap D) - F 1 := by
  have eq := fun t ht => haar_equal F (hi t) (horbit t ht)
  have hsum (U : Gate D) : ∑ t, probe F (P t) U = d * F (copySwap D) := by
    simp only [probe,← map_sum,← copies_sum,hframe,copies_nsmul,copies_swap,
      map_nsmul]
    rw [nsmul_eq_mul]
  have htot : ∑ t, (∫ U, probe F (P t) U ∂ν) = d * F (copySwap D) := by
    rw [← integral_finset_sum _ (fun t _ => hi t)]
    simp_rw [hsum]
    simp
  have h0 : (∫ U, probe F (P o) U ∂ν) = F 1 := by
    simp [hzero,probe,one_kronecker_one,copies_one]
  rw [← Finset.add_sum_erase _ _ (mem_univ o),h0] at htot
  have hrest : ∑ t ∈ univ.erase o, (∫ U, probe F (P t) U ∂ν) =
      ∑ _t ∈ univ.erase o, (∫ U, probe F (P p) U ∂ν) :=
    sum_congr rfl (fun t ht => (eq t (mem_erase.mp ht).1).trans (eq p hp).symm)
  rw [hrest,sum_const,card_erase_of_mem (mem_univ o),card_univ,nsmul_eq_mul] at htot
  exact eq_sub_of_add_eq (by rw [add_comm];exact htot)

theorem haar_qubit [MeasurableSpace (Gate Qubit)] [MeasurableMul₂ (Gate Qubit)]
    {μ : Measure (Gate Qubit)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F : MatrixTest Qubit) (hi : ∀ p, Integrable (probe F (pauli p)) μ)
    (a : PLabel) (ha : a ≠ 0) :
    (∫ U, probe F (pauli a) U ∂μ) = (2 * F (copySwap Qubit) - F 1)/3 := by
  have h := haar_frame F pauli 0 1 2 pauli_zero pauli_orbit single_frame hi a ha
  norm_num [PLabel] at h
  linarith

theorem haar_pair [MeasurableSpace (Gate EdgeSpace)] [MeasurableMul₂ (Gate EdgeSpace)]
    {μ : Measure (Gate EdgeSpace)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F : MatrixTest EdgeSpace) (hi : ∀ p, Integrable (probe F (pauli2 p)) μ)
    (a : PairLabel) (ha : a ≠ (0,0)) :
    (∫ U, probe F (pauli2 a) U ∂μ) = (4 * F (copySwap EdgeSpace) - F 1)/15 := by
  have h := haar_frame F pauli2 (0,0) (1,0) 4 pauli2_zero pauli2_orbit pair_frame hi a ha
  norm_num [PairLabel,PLabel] at h
  linarith

theorem haar_pauli_update [MeasurableSpace (Gate EdgeSpace)] [MeasurableMul₂ (Gate EdgeSpace)]
    {μ : Measure (Gate EdgeSpace)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F : MatrixTest EdgeSpace) (hi : ∀ p, Integrable (probe F (pauli2 p)) μ)
    (a : PairLabel) (ha : a ≠ (0,0)) :
    (∫ U, probe F (pauli2 a) U ∂μ) =
    (∑ p ∈ univ.erase ((0,0) : PairLabel), F (pauli2 p ⊗ₖ pauli2 p))/15 := by
  rw [haar_pair F hi a ha]
  have h := Finset.add_sum_erase _ (fun p => F (pauli2 p ⊗ₖ pauli2 p))
    (mem_univ ((0,0) : PairLabel))
  dsimp only at h
  rw [pauli2_zero,one_kronecker_one,← map_sum F (fun p => pauli2 p ⊗ₖ pauli2 p) univ,pair_frame,map_nsmul,nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← h,add_comm (F 1),add_sub_cancel_right]

end
end FinalLayer
