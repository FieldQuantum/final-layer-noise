import Paper.ReviewMaskavgProject

/-!
# S4. Loss functionals and exact gaps on each affine slice
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {m : ℕ} {A : AxisLaw μ} {g h : Cube m α → ℝ}

def single (A : AxisLaw μ) (g : Cube m α → ℝ) :=
  (∑ i, normMean μ (midpoint A g i)) / (m:ℝ)

def full (μ : Measure α) (g : Cube m α → ℝ) := |∫ x, g x ∂axes μ m|

theorem slice_gap {f : α → ℝ} (hf : Integrable f μ) :
    (∫ x, |f x| ∂μ) - |∫ x, f x ∂μ| =
      2 * min (∫ x, max (f x) 0 ∂μ) (∫ x, max (-f x) 0 ∂μ) := by
  have hp (x : α) : max (f x) 0 = (|f x| + f x)/2 := by
    rcases le_total (f x) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h]; ring
  have hn (x : α) : max (-f x) 0 = (|f x| - f x)/2 := by
    rcases le_total (f x) 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]; ring
    · rw [max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]; ring
  simp_rw [hp,hn]
  rw [integral_div,integral_div,integral_add hf.abs hf,integral_sub hf.abs hf]
  rcases le_total (∫ x, f x ∂μ) 0 with h|h
  · rw [abs_of_nonpos h,min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg h,min_eq_right (by linarith)]; ring

theorem slice_sign {f : α → ℝ} (hf : Integrable f μ)
    (h : (∫ x, |f x| ∂μ) - |∫ x, f x ∂μ| = 0) :
    (∀ᵐ x ∂μ, f x ≤ 0) ∨ (∀ᵐ x ∂μ, 0 ≤ f x) := by
  rw [slice_gap hf] at h
  rcases min_choice (∫ x, max (f x) 0 ∂μ) (∫ x, max (-f x) 0 ∂μ) with hm|hm
  · left
    rw [hm] at h
    have he := (integral_eq_zero_iff_of_nonneg (fun x => le_max_right (f x) 0)
      (hf.pos_part)).mp (by linarith)
    filter_upwards [he] with x hx using (le_max_left _ _).trans_eq hx
  · right
    rw [hm] at h
    have he := (integral_eq_zero_iff_of_nonneg (fun x => le_max_right (-f x) 0)
      (hf.neg.pos_part)).mp (by linarith)
    filter_upwards [he] with x hx using neg_nonpos.mp ((le_max_left _ _).trans_eq hx)

variable [IsProbabilityMeasure μ]

theorem per_coordinate (hg : AffineAxes A g) (i : Fin m) :
    full μ g ≤ normMean μ (midpoint A g i) ∧ normMean μ (midpoint A g i) ≤ normMean μ g := by
  refine ⟨?_,midpoint_contracts hg i⟩
  unfold full normMean
  rw [← midpoint_mean hg i]
  exact abs_integral_le_integral_abs

theorem functionals (hg : AffineAxes A g) (hm : 0 < m) :
    full μ g ≤ single A g ∧ single A g ≤ normMean μ g := by
  have h₁ := sum_le_sum (s := univ) (fun i _ => (per_coordinate hg i).1)
  have h₂ := sum_le_sum (s := univ) (fun i _ => (per_coordinate hg i).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  have h : (0:ℝ) < m := by exact_mod_cast hm
  unfold single
  rw [le_div_iff₀ h,div_le_iff₀ h,mul_comm _ (m:ℝ),mul_comm (normMean μ g) (m:ℝ)]
  exact ⟨h₁,h₂⟩

def gap (A : AxisLaw μ) (g : Cube m α → ℝ) (i : Fin m) (x : Cube m α) : ℝ :=
  (∫ u, |g (Function.update x i u)| ∂μ) - |midpoint A g i x|

theorem gap_nonnegative (hg : AffineAxes A g) (i : Fin m) (x : Cube m α) :
    0 ≤ gap A g i x := by
  rw [gap,← axis_average hg,sub_nonneg]
  exact abs_integral_le_integral_abs

theorem gap_formula (hg : AffineAxes A g) (i : Fin m) :
    Integrable (gap A g i) (axes μ m) ∧
    (∫ x, gap A g i x ∂axes μ m) = normMean μ g - normMean μ (midpoint A g i) := by
  have hi := (affine_integrable hg).abs
  have hi' := ((refresh_law μ i).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (x : Cube m α) :
      (∫ z, |g (Function.update x i (z i))| ∂axes μ m) =
        ∫ u, |g (Function.update x i u)| ∂μ :=
    map_mean (eval_law μ i) ((meas_abs hg.meas).comp (update_meas i x))
  have hx := hi'.integral_prod_left
  simp only [Function.comp_def,he] at hx
  have hm := (affine_integrable (affine_midpoint hg i)).abs
  refine ⟨hx.sub hm,?_⟩
  unfold gap normMean
  rw [integral_sub hx hm,← integrate_refresh μ i (meas_abs hg.meas) hi]

theorem gap_sum (hg : AffineAxes A g) (hm : 0 < m) :
    normMean μ g - single A g =
      (∑ i, ∫ x, gap A g i x ∂axes μ m) / m := by
  simp_rw [fun i => (gap_formula hg i).2]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (show (m:ℝ) ≠ 0 by positivity)]
  rfl

theorem equality_coordinate (hg : AffineAxes A g) (heq : single A g = normMean μ g)
    (i : Fin m) : normMean μ (midpoint A g i) = normMean μ g := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have h := gap_sum hg hm
  rw [heq,sub_self] at h
  have hz := (div_eq_zero_iff.mp h.symm).resolve_right (by positivity)
  have hs := (sum_eq_zero_iff_of_nonneg
    (fun j _ => integral_nonneg (μ := axes μ m) (gap_nonnegative hg j))).mp hz i (mem_univ _)
  exact (sub_eq_zero.mp ((gap_formula hg i).2.symm.trans hs)).symm

theorem equality_slice (hg : AffineAxes A g) (heq : single A g = normMean μ g)
    (i : Fin m) : ∀ᵐ x ∂axes μ m,
      (∀ᵐ u ∂μ, g (Function.update x i u) ≤ 0) ∨
      (∀ᵐ u ∂μ, 0 ≤ g (Function.update x i u)) := by
  obtain ⟨hi,h⟩ := gap_formula hg i
  rw [equality_coordinate hg heq i,sub_self] at h
  have ha := (integral_eq_zero_iff_of_nonneg (gap_nonnegative hg i) hi).mp h
  filter_upwards [ha] with x hx
  apply slice_sign (slice_integrable hg i x)
  rw [axis_average hg]
  exact hx

end
end Paper.ReviewMaskavg
