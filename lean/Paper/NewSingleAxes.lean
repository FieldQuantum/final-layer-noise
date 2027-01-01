import Paper.ReviewMaskavgSurface
import Paper.ReviewMaskavgCycle

/-!
# S4. The exact special-unitary distribution of the inserted rotations

Normalize a Haar unitary by the argument of its determinant. Left multiplication
by an element of SU(2) commutes with normalization. The resulting distribution
is Haar on SU(2), and the Bloch axis is unchanged pointwise.
-/
set_option autoImplicit false

namespace Paper.NewSingle
open MeasureTheory TopologicalSpace FinalLayer Paper.HaarMeasure
open Paper.ReviewMaskavg.Surface Paper.SphereAxis
noncomputable section

def qubitSpecial : Subgroup (Gate Qubit) where
  carrier := {W | W.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro A B hA hB
    change (A.val * B.val).det = 1
    rw [Matrix.det_mul, show A.val.det = 1 from hA, show B.val.det = 1 from hB, one_mul]
  inv_mem' := by
    intro A hA
    change A.val.conjTranspose.det = 1
    rw [Matrix.det_conjTranspose, show A.val.det = 1 from hA, star_one]

abbrev SU2 := ↥qubitSpecial

theorem det_SU2 (A : SU2) : A.val.val.det = 1 := A.property

instance : CompactSpace SU2 := by
  have hc : IsClosed (qubitSpecial : Set (Gate Qubit)) :=
    isClosed_eq (continuous_subtype_val.matrix_det) continuous_const
  exact ⟨isCompact_iff_isCompact_univ.mp hc.isCompact⟩

instance : BorelSpace SU2 := Subtype.borelSpace (qubitSpecial : Set (Gate Qubit))

private def entire : PositiveCompacts SU2 where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

def haarSU2 : Measure SU2 := Measure.haarMeasure entire

instance : haarSU2.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure entire

instance : IsProbabilityMeasure haarSU2 :=
  ⟨by simpa [haarSU2, entire] using Measure.haarMeasure_self (K₀ := entire)⟩

def phase (A : Gate Qubit) : ℂ :=
  Complex.exp (↑((star A.val.det).arg / 2) * Complex.I)

theorem unit_phase (A : Gate Qubit) : ‖phase A‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_pair (A : Gate Qubit) : star (phase A) * phase A = 1 := by
  rw [Complex.star_def,Complex.conj_mul',unit_phase]
  norm_num

theorem phase_det (A : Gate Qubit) : (phase A • A.val).det = 1 := by
  have hd : star A.val.det * A.val.det = 1 := (Matrix.det_of_mem_unitary A.prop).1
  have hn : ‖star A.val.det‖ = 1 := by
    have hm := congrArg norm hd
    rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hm
    rw [Complex.star_def, Complex.norm_conj]
    nlinarith [norm_nonneg A.val.det]
  have hp : phase A ^ Fintype.card Qubit = star A.val.det := by
    have he := Complex.norm_mul_exp_arg_mul_I (star A.val.det)
    rw [hn,Complex.ofReal_one,one_mul] at he
    rw [show Fintype.card Qubit = 2 by decide, phase, ← Complex.exp_nat_mul]
    exact Eq.trans (congrArg Complex.exp (by push_cast; ring)) he
  rw [Matrix.det_smul,hp,hd]

def project (A : Gate Qubit) : SU2 :=
  ⟨⟨phase A • A.val, by
    rw [unitary.mem_iff,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,phase_pair,one_smul,
      smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (phase A),phase_pair,one_smul]
    exact A.prop⟩, phase_det A⟩

theorem project_measurable : Measurable project := by
  have hd : Continuous fun A : Gate Qubit => star A.val.det :=
    continuous_subtype_val.matrix_det.star
  have hp : Measurable phase := Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    ((Complex.measurable_arg.comp hd.measurable).div_const 2)).mul_const Complex.I)
  let C := {z : ℂ // ‖z‖ = 1}
  letI : BorelSpace C := Subtype.borelSpace {z : ℂ | ‖z‖ = 1}
  let act : C × Gate Qubit → Gate Qubit := fun p =>
    ⟨p.1.val • p.2.val, by
      have hz : star p.1.val * p.1.val = 1 := by
        rw [Complex.star_def,Complex.conj_mul',p.1.property]; norm_num
      rw [unitary.mem_iff,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul,
        smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm p.1.val,hz,one_smul]
      exact p.2.prop⟩
  have hc : Continuous act :=
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hm : Measurable (fun A : Gate Qubit => act (⟨phase A, unit_phase A⟩,A)) :=
    hc.measurable.comp ((hp.subtype_mk (p := fun z : ℂ => ‖z‖ = 1)
      (h := unit_phase)).prodMk measurable_id)
  exact hm.subtype_mk (p := fun B => B ∈ qubitSpecial) (h := fun A => phase_det A)

theorem project_left (V : SU2) (A : Gate Qubit) :
    project (V.val * A) = V * project A := by
  have h : phase (V.val * A) = phase A := by
    unfold phase
    rw [show (V.val * A).val = V.val.val * A.val by rfl, Matrix.det_mul,det_SU2,one_mul]
  apply Subtype.ext
  apply Subtype.ext
  change phase (V.val * A) • (V.val.val * A.val) = V.val.val * (phase A • A.val)
  rw [h,mul_smul_comm]

/-- Left equivariance and uniqueness of normalized Haar measure determine the law. -/
theorem project_law : MeasurePreserving project haarU2 haarSU2 := by
  haveI : SecondCountableTopology SU2 := Topology.IsInducing.subtypeVal.secondCountableTopology
  haveI : IsProbabilityMeasure (haarU2.map project) :=
    isProbabilityMeasure_map project_measurable.aemeasurable
  haveI : Measure.IsMulLeftInvariant (haarU2.map project) := by
    constructor
    intro V
    have h : Measurable fun W : SU2 => V * W := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map h project_measurable]
    have he : ((V * ·) ∘ project) = project ∘ (V.val * ·) := funext fun A => (project_left V A).symm
    have hm : Measurable (V.val * ·) := measurable_const.mul measurable_id
    rw [he, ← Measure.map_map project_measurable hm,
      (measurePreserving_mul_left haarU2 V.val).map_eq]
  exact ⟨project_measurable,((Measure.haarMeasure_eq_iff entire _).mpr
    (measure_univ (μ := haarU2.map project))).symm⟩

theorem axis_project (A : Gate Qubit) : axis (project A).val = axis A := by
  have hd : dirU2 (project A).val = dirU2 A := by
    funext k
    unfold dirU2
    rw [show (project A).val.val = phase A • A.val by rfl, star_smul,
      smul_mul_assoc,smul_mul_assoc,mul_smul_comm (phase A) _ A.val,smul_smul,phase_pair,one_smul]
  apply Subtype.ext
  change vector (project A).val = vector A
  rw [vector,vector,hd]

theorem axis_law : MeasurePreserving (fun V : SU2 => axis V.val) haarSU2 law := by
  have hm : Measurable (fun V : SU2 => axis V.val) := axis_measurable.comp (measurable_subtype_coe (p := (· ∈ qubitSpecial)))
  refine ⟨hm,?_⟩
  rw [← project_law.map_eq,Measure.map_map hm project_measurable]
  have he : (fun V : SU2 => axis V.val) ∘ project = axis := funext axis_project
  rw [he]
  exact Paper.ReviewMaskavg.Surface.axis_law.map_eq

/-- The product law is normalized Euclidean area on each copy of S². -/
theorem independent_axes (m : ℕ) :
    MeasurePreserving (fun x : Cube m SU2 => fun j => axis (x j).val)
      (axes haarSU2 m) (axes law m) :=
  measurePreserving_pi _ _ (fun _ => axis_law)

end
end Paper.NewSingle
