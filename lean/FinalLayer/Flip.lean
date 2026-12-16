import FinalLayer.Axes

/-! The signed table after ignoring a binary measurement is the midpoint
of its values at antipodal directions. For affine slices this midpoint
is constant on the entire fiber. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
variable (A : AxisLaw μ)

def flipAt (i : Fin m) (x : Cube m α) := Function.update x i (A.flip (x i))
def midpoint (g : Cube m α → ℝ) (i : Fin m) (x : Cube m α) :=
  (g x + g (flipAt A i x))/2

def normMean (μ : Measure α) (g : Cube m α → ℝ) : ℝ :=
  ∫ x, |g x| ∂axes μ m

variable [IsProbabilityMeasure μ]

theorem flip_law (i : Fin m) :
    MeasurePreserving (flipAt A i) (axes μ m) (axes μ m) := by
  let h := fun j v => if j = i then A.flip v else v
  have he : flipAt A i = fun x j => h j (x j) := by
    funext x j
    by_cases e : j = i
    · subst j; simp [flipAt, h]
    · simp [flipAt,h,e]
  rw [he]
  apply measurePreserving_pi
  intro j
  by_cases e : j = i
  · simpa only [h, if_pos e] using A.symmetric
  · simp only [h, if_neg e]
    exact ⟨measurable_id, Measure.map_id⟩

variable {A} {g : Cube m α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem midpoint_update (H : AffineAxes A g) (i : Fin m) (x : Cube m α) (v : α) :
    midpoint A g i (Function.update x i v) = midpoint A g i x := by
  obtain ⟨a,b,h⟩ := H.affine i x
  have hx := h (x i)
  rw [Function.update_eq_self] at hx
  simp only [midpoint,flipAt,Function.update_self,Function.update_idem,h,hx,A.antipodal]
  ring

theorem affine_integrable (H : AffineAxes A g) : Integrable g (axes μ m) :=
  bounded_int H.meas H.bound.choose_spec

theorem midpoint_meas (H : AffineAxes A g) (i : Fin m) : Measurable (midpoint A g i) :=
  (H.meas.add (H.meas.comp (flip_law A i).measurable)).div_const _

theorem deficit_meas (H : AffineAxes A g) (i : Fin m) :
    Measurable (fun x => deficit (g x) (midpoint A g i x)) :=
  (meas_abs H.meas).sub ((((meas_flag (midpoint_meas H i)).const_mul 2).sub
    measurable_const).mul H.meas)

theorem deficit_int (H : AffineAxes A g) (i : Fin m) :
    Integrable (fun x => deficit (g x) (midpoint A g i x)) (axes μ m) := by
  obtain ⟨B,hB⟩ := H.bound
  apply bounded_int (deficit_meas H i) (B := 2*B)
  intro x
  have h := abs_le.mp (hB x)
  dsimp only [deficit,positiveFlag]
  split <;> apply abs_le.mpr <;> constructor <;> linarith [hB x, abs_nonneg (g x)]

theorem mean_deficit (H : AffineAxes A g) (i : Fin m) :
    (∫ x, deficit (g x) (midpoint A g i x) ∂axes μ m) =
      normMean μ g - normMean μ (midpoint A g i) := by
  let F := flipAt A i
  let D := midpoint A g i
  let f := fun x => deficit (g x) (D x)
  have hf : Integrable f (axes μ m) := deficit_int H i
  have hg := affine_integrable H
  have hF : Integrable (fun x => g (F x)) (axes μ m) :=
    ((flip_law A i).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hD : Integrable D (axes μ m) := ((hg.add hF).div_const 2)
  have hid : ∀ x, f x + f (F x) = (|g x| + |g (F x)|) - 2 * |D x| := by
    intro x
    have hu : D (F x) = D x := midpoint_update H i x _
    have hx : 2 * D x = g x + g (F x) := by unfold D midpoint F; ring
    dsimp only [f, deficit]
    rw [hu]
    by_cases h : 0 ≤ D x
    · rw [abs_of_nonneg h]; simp only [positiveFlag, if_pos h]; linarith
    · rw [abs_of_neg (lt_of_not_ge h)]; simp only [positiveFlag, if_neg h]; linarith
  have hfi : Integrable (fun x => f (F x)) (axes μ m) :=
    ((flip_law A i).integrable_comp hf.aestronglyMeasurable).mpr hf
  have he := integral_congr_ae (μ := axes μ m) (Filter.Eventually.of_forall hid)
  have hsum : Integrable (fun x => |g x| + |g (F x)|) (axes μ m) := hg.abs.add hF.abs
  rw [integral_add hf hfi, integral_sub hsum (hD.abs.const_mul 2),
    integral_add hg.abs hF.abs, integral_const_mul 2] at he
  have hu : (∫ x, f (F x) ∂axes μ m) = ∫ x, f x ∂axes μ m :=
    map_mean (flip_law A i) (deficit_meas H i)
  have hv : (∫ x, |g (F x)| ∂axes μ m) = ∫ x, |g x| ∂axes μ m :=
    map_mean (flip_law A i) (meas_abs H.meas)
  change (∫ x, f x ∂axes μ m) = (∫ x, |g x| ∂axes μ m) - ∫ x, |D x| ∂axes μ m
  linarith

theorem midpoint_contracts (H : AffineAxes A g) (i : Fin m) :
    normMean μ (midpoint A g i) ≤ normMean μ g := by
  rw [← sub_nonneg, ← mean_deficit H]
  apply integral_nonneg
  intro x
  change 0 ≤ deficit (g x) _
  dsimp only [deficit,positiveFlag]
  split <;> linarith [le_abs_self (g x), neg_le_abs (g x)]

end
end FinalLayer
