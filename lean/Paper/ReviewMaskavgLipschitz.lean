import Paper.ReviewMaskavgEquality

/-!
# S4. Continuity estimates for all three loss functionals
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {m : ℕ} {A : AxisLaw μ} {g h : Cube m α → ℝ}
variable [IsProbabilityMeasure μ]

theorem normMean_nonnegative (μ : Measure α) (g : Cube m α → ℝ) : 0 ≤ normMean μ g :=
  integral_nonneg fun _ => abs_nonneg _

theorem normMean_eq_zero (hg : AffineAxes A g) : normMean μ g = 0 ↔ g = 0 := by
  constructor
  · intro h
    funext x
    have hx := product_sup hg x
    change |g x| ≤ 3^m * normMean μ g at hx
    rw [h,mul_zero] at hx
    exact abs_nonpos_iff.mp hx
  · rintro rfl
    simp [normMean]

theorem normMean_triangle (hg : AffineAxes A g) (hh : AffineAxes A h) :
    normMean μ (fun x => g x + h x) ≤ normMean μ g + normMean μ h := by
  have hgi := (affine_integrable hg).abs
  have hhi := (affine_integrable hh).abs
  unfold normMean
  rw [← integral_add hgi hhi]
  exact integral_mono (affine_integrable (affine_add hg hh)).abs (hgi.add hhi)
    (fun _ => abs_add_le _ _)

theorem normMean_smul (μ : Measure α) (c : ℝ) (g : Cube m α → ℝ) :
    normMean μ (fun x => c*g x) = |c| * normMean μ g := by
  unfold normMean
  simp_rw [abs_mul]
  rw [integral_const_mul]

theorem normMean_sub (hg : AffineAxes A g) (hh : AffineAxes A h) :
    |normMean μ g - normMean μ h| ≤ normMean μ (fun x => g x - h x) := by
  unfold normMean
  rw [← integral_sub (affine_integrable hg).abs (affine_integrable hh).abs]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (((affine_integrable hg).abs.sub (affine_integrable hh).abs).abs)
    (affine_integrable (affine_sub hg hh)).abs (fun _ => abs_abs_sub_abs_le _ _))

theorem single_sub (hg : AffineAxes A g) (hh : AffineAxes A h) :
    |single A g - single A h| ≤ single A (fun x => g x - h x) := by
  unfold single
  rw [← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ m by positivity),← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  have he : midpoint A (fun x => g x - h x) i =
      fun x => midpoint A g i x - midpoint A h i x := by
    funext x
    unfold FinalLayer.midpoint
    ring
  rw [he]
  exact normMean_sub (affine_midpoint hg i) (affine_midpoint hh i)

theorem full_sub (hg : AffineAxes A g) (hh : AffineAxes A h) :
    |full μ g - full μ h| ≤ normMean μ (fun x => g x - h x) := by
  unfold full normMean
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← integral_sub (affine_integrable hg) (affine_integrable hh)]
  exact abs_integral_le_integral_abs

omit [IsProbabilityMeasure μ] in
theorem single_div (A : AxisLaw μ) (g : Cube m α → ℝ) {c : ℝ} (hc : 0 < c) :
    single A (fun x => g x / c) = single A g / c := by
  unfold single
  simp_rw [midpoint_div,fun i => FinalLayer.norm_div μ (midpoint A g i) hc]
  rw [← sum_div,div_right_comm]

omit [IsProbabilityMeasure μ] in
theorem full_div (μ : Measure α) (g : Cube m α → ℝ) {c : ℝ} (hc : 0 < c) :
    full μ (fun x => g x / c) = full μ g / c := by
  rw [full,full,integral_div,abs_div,abs_of_pos hc]

end
end Paper.ReviewMaskavg
