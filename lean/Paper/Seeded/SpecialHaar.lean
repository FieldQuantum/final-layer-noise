import Paper.HaarMeasure
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Independent special-unitary gates for the arXiv circuit ensemble

The proof of the local bounds uses normalized Haar measure on U(4). To
obtain SU(4), multiply each gate by a measurable fourth root of the inverse
determinant. Although this choice has a branch cut, it intertwines left
multiplication by every element of SU(4). Consequently the image law is
normalized Haar measure on the actual determinant-one subgroup.

`transfer` is change of variables for independent gates. Its right side
still evaluates the observable on the projected circuit. To remove that
projection one must separately prove phase invariance of the observable.
-/

set_option autoImplicit false
namespace Paper.Seeded.SpecialHaar

open MeasureTheory Matrix FinalLayer Paper.HaarMeasure TopologicalSpace

noncomputable section

/-- SU(4) as a subgroup of the two-qubit unitary group. -/
def SU4 : Subgroup (Gate EdgeSpace) where
  carrier := {U | U.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro U V hu hv
    change (U.val * V.val).det = 1
    rw [Matrix.det_mul, show U.val.det = 1 from hu, show V.val.det = 1 from hv, one_mul]
  inv_mem' := by
    intro U hu
    change (star U.val).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, show U.val.det = 1 from hu, star_one]

theorem mem_SU4 (U : Gate EdgeSpace) : U ∈ SU4 ↔ U.val.det = 1 := Iff.rfl

private lemma continuous_det : Continuous (fun U : Gate EdgeSpace => U.val.det) :=
  continuous_subtype_val.matrix_det

theorem closed_SU4 : IsClosed (SU4 : Set (Gate EdgeSpace)) :=
  isClosed_eq continuous_det continuous_const

instance : CompactSpace ↥SU4 :=
  ⟨isCompact_iff_isCompact_univ.mp closed_SU4.isCompact⟩

instance : BorelSpace ↥SU4 :=
  ⟨(borel_comap (f := fun U : ↥SU4 => U.val)).symm⟩

/-- The principal logarithm gives a Borel choice of phase, including on
the negative real axis. No continuity at the cut is needed. -/
private def phase (U : Gate EdgeSpace) : ℂ :=
  Complex.exp (-Complex.log U.val.det / 4)

private lemma phase_norm (U : Gate EdgeSpace) : ‖phase U‖ = 1 := by
  have h := congrArg (fun z : ℂ => ‖z‖) (Matrix.det_of_mem_unitary U.prop).1
  simp only [norm_mul, norm_star, norm_one] at h
  have hn : ‖U.val.det‖ = 1 := by nlinarith [norm_nonneg U.val.det]
  rw [phase, Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re, Complex.log_re,
    hn, Real.log_one, neg_zero, zero_div, Real.exp_zero]

private lemma phase_unitary (U : Gate EdgeSpace) :
    phase U • U.val ∈ unitary (Mat EdgeSpace) := by
  have h : phase U * star (phase U) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', phase_norm, Complex.ofReal_one, one_pow]
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, one_smul]
  exact U.prop.2

/-- Phase correction as a map between the original gate types. -/
def project (U : Gate EdgeSpace) : Gate EdgeSpace := ⟨phase U • U.val, phase_unitary U⟩

theorem project_phase (U : Gate EdgeSpace) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (project U).val = z • U.val :=
  ⟨phase U, phase_norm U, rfl⟩

theorem project_det (U : Gate EdgeSpace) : (project U).val.det = 1 := by
  have hne : U.val.det ≠ 0 := (Matrix.UnitaryGroup.det_isUnit U).ne_zero
  change (phase U • U.val).det = 1
  rw [Matrix.det_smul, show Fintype.card EdgeSpace = 4 by decide, phase, ← Complex.exp_nat_mul]
  rw [show (↑(4:ℕ) : ℂ) * (-Complex.log U.val.det / 4) = -Complex.log U.val.det by
    push_cast
    ring]
  rw [Complex.exp_neg, Complex.exp_log hne, inv_mul_cancel₀ hne]

theorem measurable_project : Measurable project := by
  letI : MeasurableSpace (Mat EdgeSpace) := borel (Mat EdgeSpace)
  haveI : BorelSpace (Mat EdgeSpace) := ⟨rfl⟩
  haveI : SecondCountableTopology (Mat EdgeSpace) :=
    inferInstanceAs (SecondCountableTopology (EdgeSpace → EdgeSpace → ℂ))
  have hφ : Measurable phase :=
    Complex.measurable_exp.comp ((Complex.measurable_log.comp
      continuous_det.measurable).neg.div_const _)
  have hc : Topology.IsClosedEmbedding (fun U : Gate EdgeSpace => U.val) :=
    (isClosed_unitary EdgeSpace).isClosedEmbedding_subtypeVal
  have he : MeasurableEmbedding (fun U : Gate EdgeSpace => U.val) :=
    hc.measurableEmbedding
  apply he.measurable_comp_iff.mp
  exact hφ.smul (continuous_subtype_val.measurable)

/-- The map into the special-unitary subgroup itself. -/
def toSpecial (U : Gate EdgeSpace) : ↥SU4 := ⟨project U, project_det U⟩

theorem measurable_toSpecial : Measurable toSpecial :=
  measurable_project.subtype_mk

theorem toSpecial_mul (V : ↥SU4) (U : Gate EdgeSpace) :
    toSpecial (V.val * U) = V * toSpecial U := by
  have hφ : phase (V.val * U) = phase U := by
    change Complex.exp (-Complex.log (V.val.val * U.val).det / 4) = _
    rw [Matrix.det_mul, (mem_SU4 _).mp V.prop, one_mul]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  change phase (V.val * U) • (V.val.val * U.val) = V.val.val * (phase U • U.val)
  rw [hφ, Matrix.mul_smul]

/-- The image on SU(4), proved below to be normalized Haar measure. -/
def gateSU : Measure ↥SU4 := haarU4.map toSpecial

instance : IsProbabilityMeasure gateSU :=
  isProbabilityMeasure_map measurable_toSpecial.aemeasurable

instance : gateSU.IsMulLeftInvariant where
  map_mul_left_eq_self V := by
    have hv : Measurable (fun U : ↥SU4 => V * U) :=
      (continuous_const.mul continuous_id).measurable
    have hv' : Measurable (fun U : Gate EdgeSpace => V.val * U) :=
      (continuous_const.mul continuous_id).measurable
    unfold gateSU
    rw [Measure.map_map hv measurable_toSpecial,
      show (fun U : ↥SU4 => V * U) ∘ toSpecial =
        toSpecial ∘ (fun U : Gate EdgeSpace => V.val * U) from
        funext (fun U => (toSpecial_mul V U).symm),
      ← Measure.map_map measurable_toSpecial hv', map_mul_left_eq_self]

instance : gateSU.IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior gateSU Set.univ isCompact_univ
    (by simp [Set.univ_nonempty]) (by simp) (by simp)

/-- Draw independent normalized Haar gates on SU(4) and view each as a
unitary matrix in the same type as the original circuit. -/
def circuitSU (ι : Type) [Fintype ι] : Measure (ι → Gate EdgeSpace) :=
  Measure.pi (fun _ : ι => gateSU.map Subtype.val)

instance : IsProbabilityMeasure (gateSU.map Subtype.val) :=
  isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (circuitSU ι) := by
  unfold circuitSU
  infer_instance

theorem project_preserving :
    MeasurePreserving project haarU4 (gateSU.map Subtype.val) := by
  refine ⟨measurable_project, ?_⟩
  rw [gateSU, Measure.map_map measurable_subtype_coe measurable_toSpecial]
  rfl

theorem circuit_preserving (ι : Type) [Fintype ι] :
    MeasurePreserving (fun U j => project (U j)) (circuitHaar ι) (circuitSU ι) :=
  measurePreserving_pi (fun _ : ι => haarU4) (fun _ => gateSU.map Subtype.val)
    (fun _ => project_preserving)

/-- Normalized Haar law on the determinant-one subgroup itself. -/
theorem gateSU_haar : gateSU.IsHaarMeasure ∧ IsProbabilityMeasure gateSU :=
  ⟨inferInstance, inferInstance⟩

/-- When viewed as ordinary gates, all coordinates are special unitary almost surely. -/
theorem circuitSU_det (ι : Type) [Fintype ι] :
    ∀ᵐ U ∂circuitSU ι, ∀ j, (U j).val.det = 1 := by
  rw [← (circuit_preserving ι).map_eq]
  apply (ae_map_iff (circuit_preserving ι).measurable.aemeasurable ?_).mpr
  · exact Filter.Eventually.of_forall (fun U j => project_det (U j))
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_eq_fun
      (continuous_det.measurable.comp (measurable_pi_apply j)) measurable_const)

theorem transfer {ι : Type} [Fintype ι] (F : (ι → Gate EdgeSpace) → ℝ)
    (hf : Measurable F) :
    (∫ U, F U ∂circuitSU ι) = ∫ U, F (fun j => project (U j)) ∂circuitHaar ι := by
  rw [← (circuit_preserving ι).map_eq]
  exact integral_map (circuit_preserving ι).measurable.aemeasurable hf.aestronglyMeasurable

end
end Paper.Seeded.SpecialHaar
