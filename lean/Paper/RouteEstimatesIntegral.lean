import Paper.RouteEstimatesRecords

/-!
# SM S10. Averaging the rectangular statistic over random circuits

This step allows continuous circuit ensembles. Fixed-mask prediction
changes are measurable even at zero-probability histories. Each lies in
the unit interval, so the finite mask and target sums commute with the
circuit integral.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset MeasureTheory Paper.Sampler Paper.ObservableMean
noncomputable section

variable {r c : ℕ} {U : Type} [MeasurableSpace U] {P : U → Law r c}

theorem measurable_one (hm : ∀ x, Measurable (fun u => P u x))
    (A : Masks r c) (i : Cell r c) (x : Cell r c → Bool) :
    Measurable (fun u => condBitOn (P u) A i x true) := by
  have h₀ : Measurable (fun u => marginalOn (P u) A x) :=
    Finset.measurable_sum _ fun y _ => hm y
  have h₁ : Measurable (fun u => ∑ y ∈ univ.filter
      (fun y => agreeOn A x y ∧ y i = true), P u y) := Finset.measurable_sum _ fun y _ => hm y
  simp_rw [predict_one]
  exact Measurable.ite (measurableSet_eq_fun h₀ measurable_const) measurable_const (h₁.div h₀)

theorem measurable_delta (hm : ∀ x, Measurable (fun u => P u x))
    (S : Masks r c) (w : ℕ) (i : Cell r c) :
    Measurable (fun u => delta (P u) S w i) := by
  simp_rw [ideal_record]
  refine Finset.measurable_sum _ fun x _ => (hm x).mul ?_
  by_cases h : i ∈ retained S
  · simp only [changeAt,if_pos h]
    exact continuous_abs.measurable.comp
      ((measurable_one hm _ i x).sub (measurable_one hm _ i x))
  · simp only [changeAt,if_neg h]
    exact measurable_const

variable (μ : Measure U) [IsProbabilityMeasure μ]

theorem integrable_delta (hm : ∀ x, Measurable (fun u => P u x))
    (hp : ∀ u x, 0 ≤ P u x) (sp : ∀ u, ∑ x, P u x = 1)
    (S : Masks r c) (w : ℕ) (i : Cell r c) :
    Integrable (fun u => delta (P u) S w i) μ := by
  refine Integrable.mono' (integrable_const (1:ℝ))
    (measurable_delta hm S w i).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have h := delta_range (hp u) (sp u) S w i
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem integrable_masks (hm : ∀ x, Measurable (fun u => P u x))
    (hp : ∀ u x, 0 ≤ P u x) (sp : ∀ u, ∑ x, P u x = 1)
    (q : Masks r c → ℝ) (w : ℕ) (i : Cell r c) :
    Integrable (fun u => mean q (fun S => delta (P u) S w i)) μ :=
  integrable_finset_sum _ fun S _ => (integrable_delta μ hm hp sp S w i).const_mul (q S)

theorem circuit_mask_order (hm : ∀ x, Measurable (fun u => P u x))
    (hp : ∀ u x, 0 ≤ P u x) (sp : ∀ u, ∑ x, P u x = 1)
    (q : Masks r c → ℝ) (w : ℕ) (i : Cell r c) :
    (∫ u, mean q (fun S => delta (P u) S w i) ∂μ) =
      mean q (fun S => ∫ u, delta (P u) S w i ∂μ) := by
  unfold mean
  rw [integral_finset_sum _ (fun S _ => (integrable_delta μ hm hp sp S w i).const_mul (q S))]
  exact sum_congr rfl fun S _ => integral_const_mul _ _

theorem integral_display (hm : ∀ x, Measurable (fun u => P u x))
    (hp : ∀ u x, 0 ≤ P u x) (sp : ∀ u, ∑ x, P u x = 1)
    (q : Masks r c → ℝ) (w : ℕ) :
    let f := fun u => mean q (fun S => mean (P u) (rowChange (P u) S w))
    Integrable f μ ∧ (∫ u, f u ∂μ) =
      (1/(c:ℝ)) * ∑ i ∈ bottom r c, ∫ u, mean q (fun S => delta (P u) S w i) ∂μ := by
  dsimp only
  simp_rw [mask_average]
  have hs (i : Cell r c) (_ : i ∈ bottom r c) := integrable_masks μ hm hp sp q w i
  exact ⟨(integrable_finset_sum _ hs).div_const _,by
    rw [integral_div,integral_finset_sum _ hs,one_div,inv_mul_eq_div]⟩

end
end Paper.RouteEstimates.Rectangle
