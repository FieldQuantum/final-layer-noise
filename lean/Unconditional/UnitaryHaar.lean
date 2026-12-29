import FinalLayer.GateUpdate
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Concrete normalized Haar probability measure on finite-dimensional
unitary groups `Gate D = unitary (Matrix D D ℂ)` (including U(2) and U(4)). -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory TopologicalSpace
open scoped Kronecker
noncomputable section

section UnitaryTopology

theorem continuous_matrix_star {D : Type} : Continuous (star : Mat D → Mat D) := by
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  exact Complex.continuous_conj.comp
    ((continuous_apply i).comp (continuous_apply j))

variable {D : Type} [Fintype D] [DecidableEq D]

theorem unitary_row_norm_sq (U : Gate D) (i : D) :
    ∑ j : D, ‖U.val i j‖^2 = 1 := by
  have h1 : (U.val * star U.val) i i = 1 := by
    rw [U.2.2, Matrix.one_apply_eq]
  have h2 : ((U.val * star U.val) i i).re = 1 := by rw [h1]; simp
  rw [← h2, Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [Matrix.star_apply, RCLike.star_def, Complex.mul_conj]
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem unitary_entry_norm_le_one (U : Gate D) (i j : D) :
    ‖U.val i j‖ ≤ 1 := by
  have hle : ‖U.val i j‖^2 ≤ 1 := by
    rw [← unitary_row_norm_sq U i]
    exact single_le_sum (fun k _ => sq_nonneg ‖U.val i k‖) (mem_univ j)
  nlinarith [norm_nonneg (U.val i j)]

theorem isClosed_unitary : IsClosed (unitary (Mat D) : Set (Mat D)) := by
  have h1 : IsClosed {A : Mat D | star A * A = 1} :=
    isClosed_eq (continuous_matrix_star.matrix_mul continuous_id) continuous_const
  have h2 : IsClosed {A : Mat D | A * star A = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_matrix_star) continuous_const
  have heq : (unitary (Mat D) : Set (Mat D)) =
      {A : Mat D | star A * A = 1} ∩ {A : Mat D | A * star A = 1} := by
    ext A; rfl
  rw [heq]
  exact h1.inter h2

theorem isCompact_unitary : IsCompact (unitary (Mat D) : Set (Mat D)) := by
  let cube : Set (Mat D) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
    Metric.closedBall (0 : ℂ) 1
  have hcube : IsCompact cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  refine hcube.of_isClosed_subset isClosed_unitary ?_
  intro A hA i _ j _
  simpa [Metric.mem_closedBall, dist_zero_right] using
    unitary_entry_norm_le_one ⟨A, hA⟩ i j

instance gateCompactSpace : CompactSpace (Gate D) :=
  isCompact_iff_compactSpace.mp isCompact_unitary

instance gateTopologicalGroup : IsTopologicalGroup (Gate D) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_matrix_star.comp continuous_subtype_val

instance gateSecondCountable : SecondCountableTopology (Gate D) := by
  haveI : SecondCountableTopology (Mat D) := by
    change SecondCountableTopology (D → D → ℂ)
    infer_instance
  exact Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

instance gateMeasurableSpace : MeasurableSpace (Gate D) := borel (Gate D)

instance gateBorelSpace : BorelSpace (Gate D) := ⟨rfl⟩

theorem measurable_gate_of_entries {α : Type*} [MeasurableSpace α]
    {f : α → Gate D} (h : ∀ i j, Measurable (fun x => (f x).val i j)) :
    Measurable f := by
  let emb : Gate D → (D → D → ℂ) := fun U i j => U.val i j
  have hind : Topology.IsInducing emb := Topology.IsInducing.subtypeVal
  have hval : Measurable (emb ∘ f) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i j
  have hcomap : (gateMeasurableSpace (D := D)) =
      MeasurableSpace.comap emb (inferInstance : MeasurableSpace (D → D → ℂ)) := by
    rw [gateMeasurableSpace, BorelSpace.measurable_eq (α := D → D → ℂ),
      ← borel_comap, ← hind.eq_induced]
  intro t ht
  rw [MeasurableSet, hcomap] at ht
  rcases ht with ⟨s, hs, rfl⟩
  exact hval hs

instance gateMeasurableMul₂ : MeasurableMul₂ (Gate D) :=
  ⟨continuous_mul.measurable⟩

def gateUnivCompact : PositiveCompacts (Gate D) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp [Set.univ_nonempty]

/-- Normalized Haar probability measure on `Gate D = U(|D|)`. -/
def haarGate (D : Type) [Fintype D] [DecidableEq D] : Measure (Gate D) :=
  Measure.haarMeasure (gateUnivCompact (D := D))

instance haarGate_isProbability : IsProbabilityMeasure (haarGate D) :=
  ⟨by simpa [haarGate, gateUnivCompact] using
    Measure.haarMeasure_self (K₀ := gateUnivCompact (D := D))⟩

instance haarGate_leftInvariant : (haarGate D).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

theorem continuous_conjugate (P : Mat D) :
    Continuous (fun U : Gate D => conjugate U P) := by
  have h : (fun U : Gate D => conjugate U P) =
      fun U => (star U.val * P) * U.val := rfl
  rw [h]
  exact ((continuous_matrix_star.comp continuous_subtype_val).matrix_mul continuous_const).matrix_mul
    continuous_subtype_val

theorem continuous_rotateCopies (A : Mat (D × D)) :
    Continuous (fun U : Gate D => rotateCopies U A) := by
  have hentry (i j : D) : Continuous (fun U : Gate D => U.val i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have hkr : Continuous (fun U : Gate D => U.val ⊗ₖ U.val) := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    exact (hentry i.1 j.1).mul (hentry i.2 j.2)
  have hst : Continuous (fun U : Gate D => star U.val ⊗ₖ star U.val) := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    exact (Complex.continuous_conj.comp (hentry j.1 i.1)).mul
      (Complex.continuous_conj.comp (hentry j.2 i.2))
  have heq : (fun U : Gate D => rotateCopies U A) =
      fun U => ((star U.val ⊗ₖ star U.val) * A) * (U.val ⊗ₖ U.val) := rfl
  rw [heq]
  exact (hst.matrix_mul continuous_const).matrix_mul hkr

theorem continuous_probe_integrable {F : MatrixTest D}
    (hF : Continuous F) (P : Mat D) :
    Integrable (probe F P) (haarGate D) :=
  (hF.comp (continuous_rotateCopies (P ⊗ₖ P))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem haarGate_qubit {F : MatrixTest Qubit} (hF : Continuous F)
    {a : PLabel} (ha : a ≠ 0) :
    (∫ U, probe F (pauli a) U ∂haarGate Qubit) =
      (2 * F (copySwap Qubit) - F 1) / 3 :=
  haar_qubit (μ := haarGate Qubit) F
    (fun q => continuous_probe_integrable hF (pauli q)) a ha

theorem haarGate_pauli_update {F : MatrixTest EdgeSpace} (hF : Continuous F)
    {p : PairLabel} (hp : p ≠ (0, 0)) :
    (∫ U, probe F (pauli2 p) U ∂haarGate EdgeSpace) =
      (∑ q ∈ univ.erase ((0, 0) : PairLabel), F (pauli2 q ⊗ₖ pauli2 q)) / 15 :=
  haar_pauli_update (μ := haarGate EdgeSpace) F
    (fun q => continuous_probe_integrable hF (pauli2 q)) p hp

theorem haarGate_swap_update {F : MatrixTest EdgeSpace} (hF : Continuous F) (b : Bool) :
    (∫ U, F (rotateCopies U (wireSwap b)) ∂haarGate EdgeSpace) =
      (2 / 5 : ℝ) * (F 1 + F (copySwap EdgeSpace)) :=
  haar_swap_update (μ := haarGate EdgeSpace) F
    (fun q => continuous_probe_integrable hF (pauli2 q)) b

end UnitaryTopology

end
end FinalLayer.Repaired
