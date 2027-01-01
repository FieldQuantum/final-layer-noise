import Paper.NewFinite
import Paper.RouteEstimatesIntegral
import Paper.RouteBudgetMean

/-!
# SM S11. Averaging the three errors over circuits

The outer integral is applied to the TV for each circuit. In particular,
no cancellation between different circuits is used. Prediction changes
are evaluated using true retained records, including at histories of zero
probability with the sampler's fixed convention.
-/

set_option autoImplicit false
namespace Paper.NewFinite
open Finset MeasureTheory Paper.RouteEstimates.Rectangle Paper.ObservableMean
open Paper.Empirical.Patch Paper.Sampler Paper.ChannelsConcrete
open Paper.RouteBudget (tv_measurable tv_nonnegative)
open FinalLayer (tv push)
noncomputable section

variable {r c : ℕ} {U : Type} [MeasurableSpace U] {P : U → Law r c}
  {μ : Masks r c → ℝ} {q : ℝ}

private theorem measurable_marginal (hm : ∀ x, Measurable (fun u => P u x))
    (T : Masks r c) (z : ↥T → Bool) :
    Measurable (fun u => marginalDist (P u) T z) :=
  Finset.measurable_sum _ fun x _ => hm x

private theorem measurable_proposal (hm : ∀ x, Measurable (fun u => P u x))
    (T : Masks r c) (w : ℕ) (z : ↥T → Bool) :
    Measurable (fun u => proposal (P u) embed T w z) := by
  refine Finset.measurable_prod T fun i _ => ?_
  let B := window embed T w i
  let x := pad T z
  have hd : Measurable (fun u => marginalOn (P u) B x) :=
    Finset.measurable_sum _ fun y _ => hm y
  have hn : Measurable (fun u => ∑ y ∈ univ.filter
      (fun y => agreeOn B x y ∧ y i = false), P u y) := Finset.measurable_sum _ fun y _ => hm y
  have hf : Measurable (fun u => condFalseOn (P u) B i x) :=
    Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const (hn.div hd)
  change Measurable (fun u => condBitOn (P u) B i x (x i))
  cases x i
  · exact hf
  · exact measurable_const.sub hf

theorem measurable_retained (hm : ∀ x, Measurable (fun u => P u x))
    (μ : Masks r c → ℝ) (w : ℕ) : Measurable (fun u => retainedMean (P u) μ w) :=
  Finset.measurable_sum _ fun S _ => measurable_const.mul
    (tv_measurable (measurable_marginal hm (retained S))
      (measurable_proposal hm (retained S) w))

theorem measurable_output (hm : ∀ x, Measurable (fun u => P u x))
    (μ : Masks r c → ℝ) (w : ℕ) (q : ℝ) :
    Measurable (fun u => outputTV (P u) μ w q) := by
  unfold outputTV
  refine tv_measurable ?_ ?_
  · exact fun _ => Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ =>
        (measurable_marginal hm (retained S) z).mul measurable_const)
  · exact fun _ => Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ =>
        (measurable_proposal hm (retained S) w z).mul measurable_const)

variable (ν : Measure U) [IsProbabilityMeasure ν]

/-- Retain the mask averaging inside each circuit. The full summed bound
is a sum of expectations of single-target changes, with no lost-target
conditioning and no division by the number of columns. -/
theorem average (hm : ∀ x, Measurable (fun u => P u x))
    (hp : ∀ u x, 0 ≤ P u x) (sp : ∀ u, ∑ x, P u x = 1) (w : ℕ)
    (hμ : ∀ S, 0 ≤ μ S) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    let out := fun u => outputTV (P u) μ w q
    let ret := fun u => retainedMean (P u) μ w
    let bound := fun u => predictionSum (P u) μ w
    let gap := fun u => overlap μ (target (P u) q) (approxLaw (P u) w q)
    Integrable out ν ∧ Integrable ret ν ∧ Integrable bound ν ∧ Integrable gap ν ∧
    (∫ u, out u ∂ν) ≤ (∫ u, ret u ∂ν) ∧ (∫ u, ret u ∂ν) ≤ (∫ u, bound u ∂ν) ∧
    (∫ u, bound u ∂ν) = (∑ i, ∫ u, mean μ (fun S => delta (P u) S w i) ∂ν) ∧
    (∫ u, ret u ∂ν) = (∫ u, out u ∂ν) + ∫ u, gap u ∂ν := by
  intro out ret bound gap
  have hs (i : Cell r c) (_ : i ∈ univ) := integrable_masks ν hm hp sp μ w i
  have hi : Integrable bound ν := by
    unfold bound
    simp_rw [prediction_display]
    exact integrable_finset_sum univ hs
  have he (u : U) : 0 ≤ out u ∧ out u ≤ ret u ∧ ret u ≤ bound u :=
    comparison (hp u) (sp u) w hμ hq
  have hr : Integrable ret ν := by
    refine hi.mono' (measurable_retained hm μ w).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg ((he u).1.trans (he u).2.1)]
    exact (he u).2.2
  have ho : Integrable out ν := by
    refine hr.mono' (measurable_output hm μ w q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (he u).1]
    exact (he u).2.1
  have hg : gap = fun u => ret u - out u := by
    funext u
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (decomposition (P u) w hμ hq).symm))
  refine ⟨ho,hr,hi,hg.symm ▸ hr.sub ho,integral_mono ho hr (fun u => (he u).2.1),
    integral_mono hr hi (fun u => (he u).2.2),?_,?_⟩
  · unfold bound
    simp_rw [prediction_display]
    exact integral_finset_sum univ hs
  · rw [hg,integral_sub hr ho]
    ring

end
end Paper.NewFinite
