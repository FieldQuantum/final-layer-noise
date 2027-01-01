import Paper.CycleCircuitIndependent
import Paper.EmpiricalScores
import Mathlib.Probability.Variance

/-!
# SM S10. Squared standard error under continuous circuit sampling

An observation here is the full per-circuit statistic. Its underlying
probability space may include both Haar-distributed gates and finite
conditional records. We integrate the sample mean, its squared error and
the reported squared standard error under the same product measure.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Finset MeasureTheory ProbabilityTheory Paper.Empirical Paper.ObservableMean
open Paper.CircuitDisintegration Paper.CycleCircuit
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {C : ℕ} {f : Ω → ℝ}

private theorem square_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (m : ℝ) :
    Integrable (fun x => (f x - m)^2) μ := by
  refine integrable_of_bounded_measurable ((hm.sub_const m).pow_const 2)
    (C := (1+|m|)^2) fun x => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_right (hb x) _)) _

omit [MeasurableSpace Ω] in
theorem empirical_bound (hb : ∀ x, |f x| ≤ 1) (xs : Fin C → Ω) :
    |empirical f xs| ≤ 1 := by
  by_cases hc : C = 0
  · simp [empirical, hc]
  have h : (0:ℝ) < C := by positivity
  rw [empirical, abs_div, abs_of_pos h, div_le_one h]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => hb (xs i)).trans_eq (by simp))

private theorem empirical_measurable (hf : Measurable f) :
    Measurable (empirical f : (Fin C → Ω) → ℝ) :=
  (Finset.measurable_sum univ fun i _ => hf.comp (measurable_pi_apply i)).div_const _

def independent (μ : Measure Ω) (C : ℕ) := Measure.pi (fun _ : Fin C => μ)

private theorem single_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : Measurable f) (i : Fin C) :
    (∫ zs, f (zs i) ∂independent μ C) = ∫ z, f z ∂μ :=
  mp_integral_comp ⟨measurable_pi_apply i, eval_law μ i⟩ hf

private theorem expected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hc : 0 < C) :
    (∫ zs, empirical f zs ∂independent μ C) = ∫ z, f z ∂μ := by
  haveI : IsProbabilityMeasure (independent μ C) := by unfold independent; infer_instance
  have hi (i : Fin C) (_ : i ∈ univ) : Integrable
      (fun zs => f (zs i)) (independent μ C) :=
    integrable_of_bounded_measurable (hf.comp (measurable_pi_apply i)) fun zs => hb (zs i)
  simp only [empirical, integral_div, integral_finset_sum univ hi, single_integral μ hf,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem squared_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hc : 0 < C) :
    (∫ zs, (empirical f zs - ∫ z, f z ∂μ)^2 ∂independent μ C) =
      (∫ z, (f z - ∫ x, f x ∂μ)^2 ∂μ) / C := by
  let ν := independent μ C
  haveI : IsProbabilityMeasure ν := by unfold ν independent; infer_instance
  let X := fun i (zs : Fin C → Ω) => f (zs i)
  have hL (i : Fin C) (_ : i ∈ univ) : MemLp (X i) 2 ν :=
    MemLp.of_bound (hf.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun zs => by rw [Real.norm_eq_abs]; exact hb _)
  have hi : Set.Pairwise (↑(univ : Finset (Fin C))) fun i j => IndepFun (X i) (X j) ν :=
    fun _ _ _ _ hij => ((eval_independent μ (Fin C)).indepFun hij).comp hf hf
  have hv (i : Fin C) : variance (X i) ν = ∫ z, (f z - ∫ x, f x ∂μ)^2 ∂μ := by
    rw [variance_eq_integral (hL i (mem_univ i)).aestronglyMeasurable.aemeasurable]
    unfold X ν
    rw [single_integral μ hf i]
    exact single_integral μ ((hf.sub_const _).pow_const 2) i
  have hvar := IndepFun.variance_sum hL hi
  simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hvar
  have hfun : (empirical f : (Fin C → Ω) → ℝ) =
      fun zs => (1/(C:ℝ)) * (∑ i, X i) zs := by
    funext zs
    simp only [Finset.sum_apply, X, empirical, one_div, inv_mul_eq_div]
  have hh := variance_eq_integral (μ := ν) (empirical_measurable hf).aemeasurable
  rw [show (∫ zs, empirical f zs ∂ν) = _ from expected μ hf hb hc] at hh
  rw [← hh, hfun, variance_mul, hvar]
  field_simp
  ring

/-- Under independent outer observations, the expected square of the
reported standard error equals the actual variance of the mean. -/
theorem iid_measure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hc : 1 < C) :
    let ν := independent μ C
    let m := ∫ x, f x ∂μ
    let v := ∫ x, (f x - m)^2 ∂μ
    (∫ zs, empirical f zs ∂ν) = m ∧
    (∫ zs, (empirical f zs - m)^2 ∂ν) = v / C ∧
    (∫ zs, circuitSE f zs ^ 2 ∂ν) = v / C := by
  intro ν m v
  haveI : IsProbabilityMeasure ν := by unfold ν independent; infer_instance
  have hc' : 0 < C := by omega
  have h : (1:ℝ) < C := by exact_mod_cast hc
  have hn := (sub_pos.mpr h).ne'
  have hv : (∫ zs, (empirical f zs - m)^2 ∂ν) = v / C := squared_error μ hf hb hc'
  have he (i : Fin C) : (∫ zs, (f (zs i) - m)^2 ∂ν) = v :=
    single_integral μ ((hf.sub_const m).pow_const 2) i
  have hi (i : Fin C) (_ : i ∈ univ) :
      Integrable (fun zs => (f (zs i) - m)^2) ν := by
    have hmi : Measurable (fun zs : Fin C → Ω => f (zs i)) :=
      hf.comp (measurable_pi_apply i)
    exact square_integrable hmi (fun zs => hb (zs i)) m
  have hi' : Integrable (fun zs => (empirical f zs - m)^2) ν :=
    square_integrable (μ := ν) (f := empirical f) (empirical_measurable hf)
      (empirical_bound hb) m
  refine ⟨expected μ hf hb hc', hv, ?_⟩
  simp_rw [fun zs : Fin C → Ω => circuitSE_sq f zs hc,
    fun zs : Fin C → Ω => batch_center f zs m hc']
  rw [integral_div, integral_sub (integrable_finset_sum _ hi) (hi'.const_mul _),
    integral_const_mul, hv, integral_finset_sum _ hi]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end
end Paper.RouteStatistics
