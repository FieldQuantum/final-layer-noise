import Paper.SingleSiteConcrete
import Paper.SpecialUnitary
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# S4. Rotation insertion for arbitrary integrable circuit tests
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section


open Paper.Circuit Paper.SpecialUnitary Paper.HaarMeasure Paper.SingleSiteConcrete

/-- A random transformation preserving the original law for every fixed
parameter also preserves that law on the independent product. -/
theorem random_preserving {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {R : X → Ω → Ω} (hm : Measurable fun p : Ω × X => R p.2 p.1)
    (hR : ∀ x, MeasurePreserving (R x) ν ν) :
    MeasurePreserving (fun p : Ω × X => R p.2 p.1) (ν.prod μ) ν := by
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  change (∫⁻ x, ν ((R x) ⁻¹' s) ∂μ) = ν s
  simp only [fun x => (hR x).measure_preimage hs.nullMeasurableSet,
    lintegral_const, measure_univ, mul_one]

theorem random_mean {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {R : X → Ω → Ω} (hm : Measurable fun p : Ω × X => R p.2 p.1)
    (hR : ∀ x, MeasurePreserving (R x) ν ν) {f : Ω → ℝ} (hf : Integrable f ν) :
    (∫ u, f u ∂ν) = ∫ x, ∫ u, f (R x u) ∂ν ∂μ ∧
    (∫ x, ∫ u, f (R x u) ∂ν ∂μ) = ∫ u, ∫ x, f (R x u) ∂μ ∂ν := by
  have ht := random_preserving (μ := μ) hm hR
  have hi := (ht.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : (∫ u, f u ∂ν) = ∫ p, f (R p.2 p.1) ∂ν.prod μ := by
    simpa only [ht.map_eq] using integral_map hm.aemeasurable
      (show AEStronglyMeasurable f ((ν.prod μ).map (fun p => R p.2 p.1)) by
        rw [ht.map_eq]
        exact hf.aestronglyMeasurable)
  exact ⟨he.trans (integral_prod_symm _ hi), (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

/-- The phase is chosen measurably. This permits a test of the SU(4)
gates themselves, which need not have phase-invariant extensions. -/
def detCorrection (U : Gate EdgeSpace) : ℂ :=
  Complex.exp (↑((star U.val.det).arg / 4) * Complex.I)

theorem correction_unit (U : Gate EdgeSpace) : ‖detCorrection U‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem correction_det (U : Gate EdgeSpace) :
    (detCorrection U • U.val).det = 1 := by
  have hd : star U.val.det * U.val.det = 1 := (Matrix.det_of_mem_unitary U.prop).1
  have hn : ‖star U.val.det‖ = 1 := by
    have hm := congrArg norm hd
    rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hm
    rw [Complex.star_def, Complex.norm_conj]
    nlinarith [norm_nonneg U.val.det]
  have hp : detCorrection U ^ Fintype.card EdgeSpace = star U.val.det := by
    have he := Complex.norm_mul_exp_arg_mul_I (star U.val.det)
    rw [hn,Complex.ofReal_one,one_mul] at he
    rw [show Fintype.card EdgeSpace = 4 by decide, detCorrection, ← Complex.exp_nat_mul]
    exact Eq.trans (congrArg Complex.exp (by push_cast; ring)) he
  rw [Matrix.det_smul,hp,hd]



def normalizeGate (U : Gate EdgeSpace) : SU4 :=
  ⟨⟨detCorrection U • U.val, by
    have hz : star (detCorrection U) * detCorrection U = 1 := by
      rw [Complex.star_def,Complex.conj_mul',correction_unit]; norm_num
    rw [unitary.mem_iff,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul,
      smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (detCorrection U),hz,one_smul]
    exact U.prop⟩, correction_det U⟩

theorem correction_measurable : Measurable detCorrection := by
  have hd : Continuous fun U : Gate EdgeSpace => star U.val.det :=
    continuous_subtype_val.matrix_det.star
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    ((Complex.measurable_arg.comp hd.measurable).div_const 4)).mul_const Complex.I)

theorem normalize_measurable : Measurable normalizeGate := by
  let C := {z : ℂ // ‖z‖ = 1}
  letI : BorelSpace C := Subtype.borelSpace {z : ℂ | ‖z‖ = 1}
  let act : C × Gate EdgeSpace → Gate EdgeSpace := fun p =>
    ⟨p.1.val • p.2.val, by
      have hz : star p.1.val * p.1.val = 1 := by
        rw [Complex.star_def,Complex.conj_mul',p.1.property]; norm_num
      rw [unitary.mem_iff,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul,
        smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm p.1.val,hz,one_smul]
      exact p.2.prop⟩
  have hc : Continuous act :=
    (((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hm : Measurable (fun U : Gate EdgeSpace =>
      act (⟨detCorrection U, correction_unit U⟩,U)) :=
    hc.measurable.comp ((correction_measurable.subtype_mk (p := fun z : ℂ => ‖z‖ = 1) (h := correction_unit)).prodMk measurable_id)
  exact hm.subtype_mk (p := fun V => V ∈ special) (h := fun U => correction_det U)

section
variable {L d m : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d) (W : Finset (Site L)) (enum : Fin m ≃ ↥W)

def specialFactors (x : Cube m (Gate Qubit)) (i : Fin (circuitEdges L d).length) : SU4 :=
  normalizeGate (absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (blockSingles W enum x) i)

theorem factors_measurable : Measurable (specialFactors hL hd W enum) :=
  measurable_pi_lambda _ fun i => normalize_measurable.comp
    ((measurable_pi_apply i).comp (measurable_blockAbsorb hL hd W enum))

theorem normalized_action (x : Cube m (Gate Qubit)) (U : Fin (circuitEdges L d).length → SU4) :
    circuitBorn L d (embed (leftAction (specialFactors hL hd W enum) x U)) =
      bornProb (applyAllSingles (blockSingles W enum x) (circuitState L d (embed U))) := by
  rw [circuitState_absorb_singles hL hd]
  apply SpecialUnitary.born_eq
  intro i
  let A := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (blockSingles W enum x) i
  refine ⟨detCorrection A,correction_unit A,?_⟩
  change (detCorrection A • A.val) * (U i).val.val =
    detCorrection A • (A.val * (U i).val.val)
  rw [smul_mul_assoc]

theorem special_average {f : (Fin (circuitEdges L d).length → SU4) → ℝ}
    (hf : Integrable f (productHaar _)) :
    let R := leftAction (specialFactors hL hd W enum)
    let ν := productHaar (Fin (circuitEdges L d).length)
    let μ := axes haarU2 m
    (∫ u, f u ∂ν) = ∫ x, ∫ u, f (R x u) ∂ν ∂μ ∧
    (∫ x, ∫ u, f (R x u) ∂ν ∂μ) = ∫ u, ∫ x, f (R x u) ∂μ ∂ν := by
  have hcoe : Measurable (fun U : SU4 => U.val) := measurable_subtype_coe
  letI : MeasurableMul₂ SU4 :=
    ⟨((hcoe.comp measurable_fst).mul (hcoe.comp measurable_snd)).subtype_mk
      (p := fun U => U ∈ special) (h := fun p => special.mul_mem p.1.property p.2.property)⟩
  exact random_mean (product_left_meas (factors_measurable hL hd W enum))
    (product_left haarSU4 (specialFactors hL hd W enum)) hf
end


end
end Paper.ReviewMaskavg
