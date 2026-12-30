import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Paper.SphereAxis

/-!
# S4. Haar axes and normalized surface area on the Bloch sphere

Rotation invariance of Euclidean volume gives invariance of surface area.
Averaging any projected interval over a second, independent Haar axis
identifies its probability with the one for Haar measurement axes.
Characteristic functions then identify the full measures.
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg.Surface
open MeasureTheory FinalLayer Paper.Circuit Paper.HaarMeasure Paper.SphereAxis
open scoped RealInnerProductSpace Pointwise
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1
abbrev area : Measure Sphere := (volume : Measure Space).toSphere

theorem total_area : area Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ,EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace,Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
  norm_num
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

def law : Measure Sphere := (ENNReal.ofReal (4 * Real.pi))⁻¹ • area

instance : IsProbabilityMeasure law := by
  constructor
  rw [law, Measure.smul_apply,smul_eq_mul,total_area]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top

theorem sphere_norm (x : Sphere) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

def rotate (R : Space ≃ₗᵢ[ℝ] Space) (x : Sphere) : Sphere :=
  ⟨R x.val,mem_sphere_zero_iff_norm.mpr ((R.norm_map x.val).trans (sphere_norm x))⟩

theorem cone_preimage (R : Space ≃ₗᵢ[ℝ] Space) (S : Set Sphere) :
    Set.Ioo (0:ℝ) 1 • (Subtype.val '' (rotate R ⁻¹' S)) =
    R ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
    change R (r • y.val) ∈ Set.Ioo (0:ℝ) 1 • (Subtype.val '' S)
    rw [map_smul]
    exact ⟨r,hr,_,⟨rotate R y,hy,rfl⟩,rfl⟩
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
    refine ⟨r,hr,_,⟨rotate R.symm y,?_,rfl⟩,?_⟩
    · have h : rotate R (rotate R.symm y) = y := Subtype.ext (R.apply_symm_apply y.val)
      exact Set.mem_preimage.mpr (h.symm ▸ hy)
    · apply R.injective
      rw [map_smul]
      change r • R (R.symm y.val) = R x
      rw [R.apply_symm_apply]
      exact he

theorem rotation_invariant (R : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving (rotate R) law law := by
  have hm : Measurable (rotate R) :=
    (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS,law,Measure.smul_apply,Measure.smul_apply,
    Measure.toSphere_apply' _ (hm hS),Measure.toSphere_apply' _ hS,cone_preimage,
    R.measurePreserving.measure_preimage_emb R.toMeasurableEquiv.measurableEmbedding]

def vector (W : Gate Qubit) : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm (dirU2 W)

theorem vector_norm (W : Gate Qubit) : ‖vector W‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  change Real.sqrt (∑ k, (dirU2 W k)^2) = 1
  rw [dirU2_normSq,Real.sqrt_one]

def axis (W : Gate Qubit) : Sphere := ⟨vector W,mem_sphere_zero_iff_norm.mpr (vector_norm W)⟩

theorem vector_continuous : Continuous vector :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp continuous_dirU2

theorem axis_measurable : Measurable axis :=
  vector_continuous.measurable.subtype_mk

theorem dot_eq (t : Space) (W : Gate Qubit) :
    ⟪vector W,t⟫ = dot3 t (dirU2 W) := by
  rfl

theorem radius_eq (t : Space) : radius t = ‖t‖ := by
  simp only [radius,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]
def strip (t : Space) (a b : ℝ) : Set Sphere := {x | a < ⟪x.val,t⟫ ∧ ⟪x.val,t⟫ < b}

theorem strip_measurable (t : Space) (a b : ℝ) : MeasurableSet (strip t a b) := by
  have hm : Measurable fun x : Sphere => ⟪x.val,t⟫ :=
    (continuous_subtype_val.inner continuous_const).measurable
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem strip_invariant {t u : Space} (htu : ‖t‖ = ‖u‖) (a b : ℝ) :
    law (strip t a b) = law (strip u a b) := by
  let R := Submodule.reflection (ℝ ∙ (t-u))ᗮ
  have hR : R t = u := Submodule.reflection_sub htu
  have hp : rotate R ⁻¹' strip u a b = strip t a b := by
    ext x
    change (a < ⟪R x.val,u⟫ ∧ ⟪R x.val,u⟫ < b) ↔ _
    rw [← hR,R.inner_map_map]
    rfl
  rw [← hp]
  exact (rotation_invariant R).measure_preimage (strip_measurable u a b).nullMeasurableSet

theorem haar_invariant {t u : Space} (htu : ‖t‖ = ‖u‖) (a b : ℝ) :
    haarU2 (axis ⁻¹' strip t a b) = haarU2 (axis ⁻¹' strip u a b) := by
  by_cases hab : a ≤ b
  · by_cases ht : t = 0
    · have hu : u = 0 := norm_eq_zero.mp (htu.symm.trans (norm_eq_zero.mpr ht))
      rw [ht,hu]
    have hr : 0 < radius t := (norm_pos_iff.mpr ht).trans_eq (radius_eq t).symm
    have he : radius t = radius u := (radius_eq t).trans (htu.trans (radius_eq u).symm)
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change haarU2.real {W | a < ⟪vector W,t⟫ ∧ ⟪vector W,t⟫ < b} =
      haarU2.real {W | a < ⟪vector W,u⟫ ∧ ⟪vector W,u⟫ < b}
    simp only [dot_eq,uniformProjection_dirU2 _ hr _ _ hab,
      uniformProjection_dirU2 _ (hr.trans_eq he) _ _ hab,he]
  have h (v : Space) : strip v a b = ∅ := by
    ext x
    exact iff_false_intro fun h => hab (h.1.trans h.2).le
  rw [h,h]

/-- Average the projected interval over a pair of independent axes.
Rotational invariance fixes the inner integral for each Haar draw.
The exact Haar projection law fixes it in the opposite order. -/
theorem projected_interval (t : Space) (a b : ℝ) :
    law (strip t a b) = haarU2 (axis ⁻¹' strip t a b) := by
  let S := {p : Sphere × Gate Qubit | p.1 ∈ strip (‖t‖ • vector p.2) a b}
  have hS : MeasurableSet S := by
    have hm : Measurable fun p : Sphere × Gate Qubit => ⟪p.1.val,‖t‖ • vector p.2⟫ :=
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_const.smul (vector_continuous.comp continuous_snd))).measurable
    exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hleft (W : Gate Qubit) : law ((fun x => (x,W)) ⁻¹' S) = law (strip t a b) := by
    change law (strip (‖t‖ • vector W) a b) = _
    exact strip_invariant (by rw [norm_smul,Real.norm_eq_abs,abs_norm,vector_norm,mul_one]) a b
  have hright (x : Sphere) : haarU2 (Prod.mk x ⁻¹' S) = haarU2 (axis ⁻¹' strip t a b) := by
    have he : Prod.mk x ⁻¹' S = axis ⁻¹' strip (‖t‖ • x.val) a b := by
      ext W
      change (a < ⟪x.val,‖t‖ • vector W⟫ ∧ ⟪x.val,‖t‖ • vector W⟫ < b) ↔
        (a < ⟪vector W,‖t‖ • x.val⟫ ∧ ⟪vector W,‖t‖ • x.val⟫ < b)
      rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
    rw [he]
    exact haar_invariant (by rw [norm_smul,Real.norm_eq_abs,abs_norm,sphere_norm,mul_one]) a b
  have h := (Measure.prod_apply_symm (μ := law) (ν := haarU2) hS).symm.trans
    (Measure.prod_apply hS)
  simpa only [hleft,hright,lintegral_const,measure_univ,mul_one] using h

theorem projected_law (t : Space) :
    haarU2.map (fun W => ⟪vector W,t⟫) = law.map (fun x => ⟪x.val,t⟫) := by
  have h₁ : Measurable fun W => ⟪vector W,t⟫ :=
    (vector_continuous.inner continuous_const).measurable
  have h₂ : Measurable fun x : Sphere => ⟪x.val,t⟫ :=
    (continuous_subtype_val.inner continuous_const).measurable
  apply Real.measure_ext_Ioo_rat
  intro a b
  rw [Measure.map_apply h₁ measurableSet_Ioo,Measure.map_apply h₂ measurableSet_Ioo]
  exact (projected_interval t a b).symm

/-- All linear projections agree, hence so do the characteristic functions
and the two distributions in Euclidean three-space. -/
theorem vector_law :
    haarU2.map vector = law.map (fun x => x.val) := by
  apply Measure.ext_of_charFun
  funext t
  let F : ℝ → ℂ := fun r => Complex.exp (r * Complex.I)
  let H : Space → ℝ := fun x => ⟪x,t⟫
  have hf : Measurable F := Complex.measurable_exp.comp
    (Complex.measurable_ofReal.mul_const Complex.I)
  have hh : Measurable H := (continuous_id.inner continuous_const).measurable
  have he : (haarU2.map vector).map H = (law.map (fun x => x.val)).map H := by
    rw [Measure.map_map hh vector_continuous.measurable,
      Measure.map_map hh measurable_subtype_coe]
    exact projected_law t
  have hi : (∫ z, F z ∂(haarU2.map vector).map H) =
      ∫ z, F z ∂(law.map (fun x => x.val)).map H := by rw [he]
  rw [integral_map hh.aemeasurable hf.aestronglyMeasurable,
    integral_map hh.aemeasurable hf.aestronglyMeasurable] at hi
  exact hi

/-- The Bloch axis has exactly the law dΩ/(4π) on the unit sphere,
where dΩ is the surface measure induced by Euclidean volume. -/
theorem axis_law : MeasurePreserving axis haarU2 law := by
  refine ⟨axis_measurable,?_⟩
  ext S hS
  have hval : MeasurableEmbedding (fun x : Sphere => x.val) :=
    MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere.measurableSet)
  have he := congrArg (fun μ : Measure Space => μ (Subtype.val '' S)) vector_law
  dsimp only at he
  rw [Measure.map_apply vector_continuous.measurable (hval.measurableSet_image' hS),
    hval.map_apply] at he
  have hpre : vector ⁻¹' (Subtype.val '' S) = axis ⁻¹' S := by
    change (Subtype.val ∘ axis) ⁻¹' (Subtype.val '' S) = _
    rw [Set.preimage_comp,Set.preimage_image_eq _ Subtype.val_injective]
  rw [hpre,Set.preimage_image_eq _ Subtype.val_injective] at he
  rw [Measure.map_apply axis_measurable hS]
  exact he

theorem independent_axes (m : ℕ) :
    MeasurePreserving (fun w : Cube m (Gate Qubit) => fun i => axis (w i))
      (axes haarU2 m) (axes law m) :=
  measurePreserving_pi _ _ (fun _ => axis_law)

end
end Paper.ReviewMaskavg.Surface
