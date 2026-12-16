import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import FinalLayer.GateUpdate
import FinalLayer.Rotations

/-!
# Concrete Haar Probability Measure on Unitary Groups `U(D)`

This module eliminates the abstract measure hypotheses of `FinalLayer.Haar` and
`FinalLayer.Rotations` by constructing the concrete, unique left- and
right-invariant Haar probability measure on `FinalLayer.Gate D` (in particular
`U(2)` and `U(4)`) using Mathlib's `Measure.haarMeasure` on compact topological
groups.
-/

set_option autoImplicit false
namespace Paper.HaarMeasure
open Finset Matrix MeasureTheory TopologicalSpace FinalLayer
open scoped Kronecker
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Every entry of a unitary matrix has complex norm at most `1`. -/
theorem unitary_entry_norm_le_one (U : Gate D) (i j : D) : ‖U.val i j‖ ≤ 1 := by
  have hU : star U.val * U.val = 1 := unitary.coe_star_mul_self U
  have hdiag : (star U.val * U.val) j j = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hdiag
  have hre : ∑ k : D, ‖U.val k j‖ ^ 2 = 1 := by
    have := congrArg Complex.re hdiag
    simp only [map_sum, Matrix.star_apply, Complex.star_def, Complex.one_re] at this
    have hterm : ∀ k : D, (starRingEnd ℂ (U.val k j) * U.val k j).re = ‖U.val k j‖ ^ 2 := by
      intro k
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [hterm] using this
  have hle : ‖U.val i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact single_le_sum (fun k _ => sq_nonneg ‖U.val k j‖) (mem_univ i)
  nlinarith [norm_nonneg (U.val i j)]

/-- The unitary group `unitary (Mat D)` is a closed subset of `Mat D`. -/
theorem isClosed_unitary (D : Type) [Fintype D] [DecidableEq D] :
    IsClosed (unitary (Mat D) : Set (Mat D)) := by
  have h1 : IsClosed {M : Mat D | star M * M = 1} :=
    isClosed_eq (continuous_star.mul continuous_id) continuous_const
  have h2 : IsClosed {M : Mat D | M * star M = 1} :=
    isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have heq : (unitary (Mat D) : Set (Mat D)) =
      {M : Mat D | star M * M = 1} ∩ {M : Mat D | M * star M = 1} := by
    ext M
    simp [unitary.mem_iff]
  rw [heq]
  exact h1.inter h2

/-- The unitary group `Gate D` is compact. -/
instance instCompactSpaceGate (D : Type) [Fintype D] [DecidableEq D] :
    CompactSpace (Gate D) := by
  rw [← isCompact_univ_iff]
  have hbox : IsCompact {M : Mat D | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) 1} := by
    have hinner : ∀ i : D, IsCompact {v : D → ℂ | ∀ j, v j ∈ Metric.closedBall (0 : ℂ) 1} := by
      intro i
      have heq : {v : D → ℂ | ∀ j, v j ∈ Metric.closedBall (0 : ℂ) 1} =
          Set.univ.pi (fun (_ : D) => Metric.closedBall (0 : ℂ) 1) := by
        ext v; simp [Set.mem_pi]
      rw [heq]
      exact isCompact_univ_pi (fun (_ : D) => isCompact_closedBall (0 : ℂ) 1)
    have heq2 : {M : Mat D | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) 1} =
        Set.univ.pi (fun (_ : D) => {v : D → ℂ | ∀ j, v j ∈ Metric.closedBall (0 : ℂ) 1}) := by
      ext M
      exact ⟨fun h i _ j => h i j, fun h i j => h i (Set.mem_univ i) j⟩
    rw [heq2]
    exact isCompact_univ_pi hinner
  have hsub : (unitary (Mat D) : Set (Mat D)) ⊆
      {M : Mat D | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) 1} := by
    intro M hM i j
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact unitary_entry_norm_le_one ⟨M, hM⟩ i j
  have hcomp : IsCompact (unitary (Mat D) : Set (Mat D)) :=
    hbox.of_isClosed_subset (isClosed_unitary D) hsub
  exact isCompact_iff_isCompact_univ.mp hcomp

/-- `Gate D` is a topological group (multiplication and inversion are continuous). -/
instance instIsTopologicalGroupGate (D : Type) [Fintype D] [DecidableEq D] :
    IsTopologicalGroup (Gate D) where
  continuous_mul := continuous_mul
  continuous_inv := by
    change Continuous (fun U : Gate D => (⟨star U.val, unitary.star_mem U.prop⟩ : Gate D))
    exact (continuous_star.comp continuous_subtype_val).subtype_mk _

/-- `Gate D` is second-countable (as a subtype of the finite product `D → D → ℂ`). -/
instance instSecondCountableGate (D : Type) [Fintype D] [DecidableEq D] :
    SecondCountableTopology (Gate D) := by
  haveI : SecondCountableTopology (Mat D) :=
    inferInstanceAs (SecondCountableTopology (D → D → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Borel measurable space on `Gate D`. -/
instance instMeasurableSpaceGate (D : Type) [Fintype D] [DecidableEq D] :
    MeasurableSpace (Gate D) := borel (Gate D)

instance instBorelSpaceGate (D : Type) [Fintype D] [DecidableEq D] :
    BorelSpace (Gate D) := ⟨rfl⟩

instance instMeasurableMul₂Gate (D : Type) [Fintype D] [DecidableEq D] :
    MeasurableMul₂ (Gate D) :=
  ⟨continuous_mul.measurable⟩

/-- `Set.univ` as a `PositiveCompacts` of the compact group `Gate D`. -/
def univPositiveCompact (D : Type) [Fintype D] [DecidableEq D] :
    PositiveCompacts (Gate D) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp [Set.univ_nonempty]

/-- Concrete normalized Haar probability measure on `Gate D` (`U(D)`). -/
def gateHaar (D : Type) [Fintype D] [DecidableEq D] : Measure (Gate D) :=
  Measure.haarMeasure (univPositiveCompact D)

instance instIsHaarMeasureGateHaar (D : Type) [Fintype D] [DecidableEq D] :
    (gateHaar D).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (univPositiveCompact D)

instance instIsProbabilityMeasureGateHaar (D : Type) [Fintype D] [DecidableEq D] :
    IsProbabilityMeasure (gateHaar D) :=
  ⟨by simpa [gateHaar, univPositiveCompact] using
    Measure.haarMeasure_self (K₀ := univPositiveCompact D)⟩

/-- Because `Gate D` is compact, its normalized Haar measure is also right-invariant. -/
instance instIsMulRightInvariantGateHaar (D : Type) [Fintype D] [DecidableEq D] :
    (gateHaar D).IsMulRightInvariant := by
  constructor
  intro g
  let μ := gateHaar D
  let ν := μ.map (· * g)
  have hmeas : Measurable (fun U : Gate D => U * g) :=
    (continuous_id.mul continuous_const).measurable
  haveI hprob : IsProbabilityMeasure ν :=
    MeasureTheory.isProbabilityMeasure_map hmeas.aemeasurable
  haveI hhaarν : ν.IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μ g
  have hsmul : ν = (Measure.haarScalarFactor ν μ) • μ :=
    Measure.isMulLeftInvariant_eq_smul ν μ
  have huniv := congrArg (fun m : Measure (Gate D) => m Set.univ) hsmul
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
  have hone : Measure.haarScalarFactor ν μ = 1 := by
    rw [← ENNReal.coe_inj]
    simpa using huniv.symm
  change ν = μ
  rw [hsmul, hone, one_smul]

/-- Concrete Haar measure on `U(2)` (`Gate Qubit`). -/
abbrev haarU2 : Measure (Gate Qubit) := gateHaar Qubit

/-- Concrete Haar measure on `U(4)` (`Gate EdgeSpace`). -/
abbrev haarU4 : Measure (Gate EdgeSpace) := gateHaar EdgeSpace

/-- Concrete product Haar probability measure on a finite family of `U(4)` gates. -/
def circuitHaar (ι : Type) [Fintype ι] : Measure (ι → Gate EdgeSpace) :=
  Measure.pi (fun _ : ι => haarU4)

instance instIsProbabilityMeasureCircuitHaar (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (circuitHaar ι) := by
  unfold circuitHaar
  infer_instance

/-- Every continuous real-valued function on `Gate D` is integrable against `gateHaar D`. -/
theorem continuous_integrable_gateHaar {f : Gate D → ℝ} (hf : Continuous f) :
    Integrable f (gateHaar D) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Concrete single-qubit Haar twirl on `U(2)` (instantiating `FinalLayer.haar_qubit`). -/
theorem concrete_haar_qubit (F : MatrixTest Qubit)
    (hc : ∀ p, Continuous (probe F (pauli p))) (a : PLabel) (ha : a ≠ 0) :
    (∫ U, probe F (pauli a) U ∂haarU2) = (2 * F (copySwap Qubit) - F 1) / 3 :=
  haar_qubit F (fun p => continuous_integrable_gateHaar (hc p)) a ha

/-- Concrete two-qubit Pauli Haar twirl on `U(4)` (instantiating `FinalLayer.haar_pauli_update`). -/
theorem concrete_haar_pauli_update (F : MatrixTest EdgeSpace)
    (hc : ∀ p, Continuous (probe F (pauli2 p))) (a : PairLabel) (ha : a ≠ (0, 0)) :
    (∫ U, probe F (pauli2 a) U ∂haarU4) =
      (∑ p ∈ univ.erase ((0, 0) : PairLabel), F (pauli2 p ⊗ₖ pauli2 p)) / 15 :=
  haar_pauli_update F (fun p => continuous_integrable_gateHaar (hc p)) a ha

/-- Concrete two-qubit swap Haar twirl on `U(4)` (instantiating `FinalLayer.haar_swap_update`). -/
theorem concrete_haar_swap_update (F : MatrixTest EdgeSpace)
    (hc : ∀ p, Continuous (probe F (pauli2 p))) (left : Bool) :
    (∫ U, F (rotateCopies U (wireSwap left)) ∂haarU4) =
      (2 / 5 : ℝ) * (F 1 + F (copySwap EdgeSpace)) :=
  haar_swap_update F (fun p => continuous_integrable_gateHaar (hc p)) left

end
end Paper.HaarMeasure
