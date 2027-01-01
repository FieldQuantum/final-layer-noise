import Paper.ReviewMaskavgCompact
import Paper.ReviewMaskavgRotations

/-!
# S4. Exterior record sums and compact comparison at fixed gates
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section


variable {α Z : Type*} [MeasurableSpace α] [Fintype Z] {μ : Measure α}
  [IsProbabilityMeasure μ] {m : ℕ} {A : AxisLaw μ}

theorem record_norm {g : Cube m α → ℝ} (hg : AffineAxes A g) :
    Integrable (fun x => tableNorm (fun s => g (orient A s x))) (axes μ m) ∧
    (∫ x, tableNorm (fun s => g (orient A s x)) ∂axes μ m) = 2^m * normMean μ g := by
  have hi (s : Bits m) : Integrable (fun x => |g (orient A s x)|) (axes μ m) :=
    ((orientation_law A s).integrable_comp (affine_integrable hg).abs.aestronglyMeasurable).mpr
      (affine_integrable hg).abs
  unfold tableNorm
  refine ⟨integrable_finset_sum _ (fun s _ => hi s),?_⟩
  rw [integral_finset_sum _ (fun s _ => hi s)]
  simp_rw [fun s => map_mean (orientation_law A s) (meas_abs hg.meas)]
  simp [normMean,Bits,Fintype.card_fun]

theorem record_one {g : Cube m α → ℝ} (hg : AffineAxes A g) (i : Fin m) :
    Integrable (fun x => eraseOne (fun s => g (orient A s x)) i) (axes μ m) ∧
    (∫ x, eraseOne (fun s => g (orient A s x)) i ∂axes μ m) =
      2^m * normMean μ (midpoint A g i) := by
  have h (x : Cube m α) :
      eraseOne (fun s => g (orient A s x)) i = tableNorm (fun s => midpoint A g i (orient A s x)) := by
    unfold eraseOne tableNorm
    refine sum_congr rfl fun s _ => ?_
    rw [signs_two hg, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp_rw [h]
  exact record_norm (affine_midpoint hg i)

theorem record_all {g : Cube m α → ℝ} (hg : AffineAxes A g) (x : Cube m α) :
    eraseAll (fun s => g (orient A s x)) = 2^m * full μ g := by
  have h : fiber univ (fun _ : Fin m => false) = univ := by ext; simp [mem_fiber]
  have he := signs_sum hg univ x (fun _ => false)
  rw [h,card_univ,Fintype.card_fin,project_all hg] at he
  rw [eraseAll,he,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2^m by positivity)]
  rfl



/-- Joint formulas over any finite family of exterior records. The functions
are the positive-spin entries, with all record probabilities included. -/
theorem records {g : Z → Cube m α → ℝ} (hg : ∀ z, AffineAxes A (g z)) :
    let T := fun x z s => g z (orient A s x)
    (∫ x, ∑ z, tableNorm (T x z) ∂axes μ m) = 2^m * ∑ z, normMean μ (g z) ∧
    (∑ i, ∫ x, ∑ z, eraseOne (T x z) i ∂axes μ m) / (m:ℝ) = 2^m * ∑ z, single A (g z) ∧
    (∫ x, ∑ z, eraseAll (T x z) ∂axes μ m) = 2^m * ∑ z, full μ (g z) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [integral_finset_sum _ (fun z _ => (record_norm (hg z)).1),mul_sum]
    exact sum_congr rfl fun z _ => (record_norm (hg z)).2
  · have h (i : Fin m) :
        (∫ x, ∑ z, eraseOne (fun s => g z (orient A s x)) i ∂axes μ m) =
          2^m * ∑ z, normMean μ (midpoint A (g z) i) := by
      rw [integral_finset_sum _ (fun z _ => (record_one (hg z) i).1),mul_sum]
      exact sum_congr rfl fun z _ => (record_one (hg z) i).2
    simp_rw [h]
    rw [← mul_sum,sum_comm,mul_div_assoc]
    simp only [single,Finset.sum_div]
  · simp_rw [fun z => record_all (hg z)]
    rw [integral_const,show (axes μ m).real Set.univ = 1 by simp,one_smul,mul_sum]


end
end Paper.ReviewMaskavg
