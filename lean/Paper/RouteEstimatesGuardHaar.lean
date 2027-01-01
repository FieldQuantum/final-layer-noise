import Paper.RouteEstimatesHaar
import Paper.RouteEstimatesGuardMean

/-!
# SM S10. Bias from the final denominator rules in the displayed average

The bounds apply to exact input probabilities, after averaging over the
ideal record, an arbitrary normalized mask distribution and independent
SU(4) gates on the rectangle.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset MeasureTheory Paper.Sampler Paper.ObservableMean
open Paper.SpecialUnitary (productHaar)
noncomputable section

variable {r c : ℕ} {q : Masks r c → ℝ} {g : Predictor r c} {η : ℝ}

def guardedMean (g : Predictor r c) (q : Masks r c → ℝ) (d w : ℕ) (U : Ensemble r c d) :=
  mean q (fun S => mean (born r c d U) (guardedRow g (born r c d U) S w))

private theorem measurable_history (d : ℕ) (H : Masks r c) (x : Cell r c → Bool) :
    Measurable (fun U => marginalOn (born r c d U) H x) :=
  Finset.measurable_sum _ fun y _ => born_measurable r c d y

theorem guard_display (hq : ∀ S, 0 ≤ q S) (sq : ∑ S, q S = 1) (d w : ℕ)
    (hm : ∀ H i x, Measurable (fun U => g (born r c d U) H i x))
    (he : ∀ (U : Ensemble r c d) (S : Masks r c),
      let P := born r c d U
      |mean P (guardedRow g P S w) - rowMean P S w| ≤ η) :
    let μ := productHaar (Index r c d)
    Integrable (guardedMean g q d w) μ ∧
    |(∫ U, guardedMean g q d w U ∂μ) - (1/(c:ℝ)) * ∑ i ∈ bottom r c,
      ∫ U, mean q (fun S => delta (born r c d U) S w i) ∂μ| ≤ η := by
  intro μ
  have hm' : Measurable (guardedMean g q d w) := by
    refine Finset.measurable_sum _ fun S _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => (born_measurable r c d x).mul ?_
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    by_cases hi : i ∈ retained S
    · simp only [test,if_pos hi]
      exact continuous_abs.measurable.comp ((hm _ i x).sub (hm _ i x))
    · simp only [test,if_neg hi]
      exact measurable_const
  have bound : ∀ᵐ U ∂μ, ‖guardedMean g q d w U - circuitMean q d w U‖ ≤ η := by
    refine Filter.Eventually.of_forall fun U => ?_
    rw [Real.norm_eq_abs,guardedMean,circuitMean]
    simp_rw [ideal_row]
    unfold mean
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ S, q S * η := by
        apply sum_le_sum
        intro S _
        rw [← mul_sub,abs_mul,abs_of_nonneg (hq S)]
        exact mul_le_mul_of_nonneg_left (he U S) (hq S)
      _ = _ := by rw [← sum_mul,sq,one_mul]
  obtain ⟨hi,eq⟩ := haar_display r c d w q
  have hi' : Integrable (fun U => guardedMean g q d w U - circuitMean q d w U) μ :=
    Integrable.mono' (integrable_const η)
      (hm'.aestronglyMeasurable.sub hi.aestronglyMeasurable) bound
  have hf : Integrable (guardedMean g q d w) μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hi'.add hi
  refine ⟨hf,?_⟩
  rw [← eq,← integral_sub hf hi]
  simpa using norm_integral_le_of_norm_le_const bound

theorem depth_eight_haar (hr : 0 < r) (hc : 0 < c) (hn : r*c ≤ 64)
    (hq : ∀ S, 0 ≤ q S) (sq : ∑ S, q S = 1) (w : ℕ) :
    let μ := productHaar (Index r c 8)
    let f := guardedMean (absoluteFloor (1/10^300)) q 8 w
    Integrable f μ ∧ |(∫ U, f U ∂μ) - (1/(c:ℝ)) * ∑ i ∈ bottom r c,
      ∫ U, mean q (fun S => delta (born r c 8 U) S w i) ∂μ| ≤ 1/10^280 := by
  refine guard_display hq sq 8 w ?_ (fun U S =>
    (depth_eight hr hc hn (born_nonneg U) (born_sum U) S w).le)
  intro H i x
  have h : Measurable (fun U => ones (born r c 8 U) H i x) :=
    Finset.measurable_sum _ fun y _ => born_measurable r c 8 y
  exact h.div (measurable_const.max (measurable_history 8 H x))

theorem depth_six_haar (hr : 0 < r) (hc : 0 < c) (hn : c ≤ 10)
    (hq : ∀ S, 0 ≤ q S) (sq : ∑ S, q S = 1) (w : ℕ) :
    let μ := productHaar (Index r c 6)
    let f := guardedMean (relativeFloor (1/10^30)) q 6 w
    Integrable f μ ∧ |(∫ U, f U ∂μ) - (1/(c:ℝ)) * ∑ i ∈ bottom r c,
      ∫ U, mean q (fun S => delta (born r c 6 U) S w i) ∂μ| ≤ 2048/10^30 := by
  refine guard_display hq sq 6 w ?_ (fun U S =>
    depth_six hr hc hn (born_nonneg U) (born_sum U) S w)
  intro H i x
  exact Measurable.ite (measurableSet_lt measurable_const
    ((measurable_history 6 H x).div (measurable_history 6 (earlier H i) x)))
    (measurable_one (born_measurable r c 6) H i x) measurable_const

end
end Paper.RouteEstimates.Rectangle
