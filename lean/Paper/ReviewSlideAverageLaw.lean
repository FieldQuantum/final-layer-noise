import Paper.ReviewSlideAverageCut

/-!
# Averaging over terminal gates before summation over the exterior Born law
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section


namespace Cut

theorem sqrt_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (h : Integrable f μ) : Integrable (fun u => Real.sqrt (f u)) μ := by
  refine (h.abs.add (integrable_const 1)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun u => ?_
  change ‖Real.sqrt (f u)‖ ≤ |f u| + 1
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [le_abs_self (f u), abs_nonneg (f u), sq_nonneg |f u|]⟩

variable {L d K r : ℕ}
variable (P : Plan L d K r) (E R : Finset (Site L)) (A : Finset (Finset ↥R))

theorem averaged (he : Disjoint E P.region) (hr : R ⊆ P.allowed) :
    (∫ U, score E R A (circuitState L d U) ∂circuitHaar (Location L d)) =
    ∫ U, ∑ e, weight E e (before P E U) *
      ∫ W, Slice.mean A (branch P E R e U W) ∂circuitHaar (Location L d)
        ∂circuitHaar (Location L d) := by
  rw [resampled P E R A he hr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  unfold score
  have hi (e) : Integrable (fun W => Slice.mean A (branch P E R e U W))
      (circuitHaar (Location L d)) := (Slice.continuous_mean A
    (branch_continuous P E R e U)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [factor P E R he,Slice.mean_scale _ _ (weight_nonneg _ _ _)]
  rw [integral_finset_sum _ (fun e _ => (hi e).const_mul _)]
  simp_rw [integral_const_mul]

theorem moment_int (he : Disjoint E P.region) (e : ↥E → Bool) :
    Integrable (fun U => weight E e (before P E U) *
      Real.sqrt (Slice.moment (circuitHaar (Location L d)) A (branch P E R e U)))
      (circuitHaar (Location L d)) := by
  let f := fun U W z => joint E e R z (after P E U W)
  let μ := circuitHaar (Location L d)
  have hi (S) : Integrable (fun t : Table L d × Table L d => walsh (f t.1 t.2) S ^ 2) (μ.prod μ) :=
    ((Slice.continuous_walsh (fun z => continuous_joint E e R z (continuous_after P E)) S).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun U => Slice.moment μ A (f U)) μ :=
    integrable_finset_sum A fun S _ => (hi S).integral_prod_left
  refine (sqrt_int hi').congr (Filter.Eventually.of_forall fun U => ?_)
  have hf : f U = fun W z => weight E e (before P E U) * branch P E R e U W z :=
    funext (fun W => factor P E R he e U W)
  change Real.sqrt (Slice.moment μ A (f U)) = weight E e (before P E U) *
    Real.sqrt (Slice.moment μ A (branch P E R e U))
  rw [hf,Slice.moment_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (weight_nonneg _ _ _)]

theorem average_bound (he : Disjoint E P.region) (hr : R ⊆ P.allowed) :
    (∫ U, score E R A (circuitState L d U) ∂circuitHaar (Location L d)) ≤
    ∫ U, ∑ e, weight E e (before P E U) *
      Real.sqrt (Slice.moment (circuitHaar (Location L d)) A (branch P E R e U))
        ∂circuitHaar (Location L d) := by
  have hi := (continuous_score E R A (continuous_after P E)).integrable_of_hasCompactSupport
    (μ := (circuitHaar (Location L d)).prod (circuitHaar (Location L d)))
    (HasCompactSupport.of_compactSpace _)
  rw [resampled P E R A he hr]
  refine integral_mono hi.integral_prod_left (integrable_finset_sum _ fun e _ =>
    moment_int P E R A he e) (fun U => ?_)
  change (∫ W, score E R A (after P E U W) ∂circuitHaar (Location L d)) ≤ _
  have hj (e) : Integrable (fun W => Slice.mean A (branch P E R e U W))
      (circuitHaar (Location L d)) := (Slice.continuous_mean A
    (branch_continuous P E R e U)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold score
  simp_rw [factor P E R he,Slice.mean_scale _ _ (weight_nonneg _ _ _)]
  rw [integral_finset_sum _ (fun e _ => (hj e).const_mul _)]
  refine sum_le_sum fun e _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (Slice.mean_sqrt _ A (branch_continuous P E R e U)) (weight_nonneg _ _ _)

theorem uniform_bound (he : Disjoint E P.region) (hr : R ⊆ P.allowed) {C : ℝ}
    (hb : ∀ U e, 0 < weight E e (before P E U) →
      Real.sqrt (Slice.moment (circuitHaar (Location L d)) A (branch P E R e U)) ≤ C) :
    (∫ U, score E R A (circuitState L d U) ∂circuitHaar (Location L d)) ≤ C := by
  refine (average_bound P E R A he hr).trans ?_
  have h : (∫ _U, C ∂circuitHaar (Location L d)) = C := by simp
  refine le_trans ?_ h.le
  refine integral_mono (integrable_finset_sum _ fun e _ => moment_int P E R A he e)
    (integrable_const _) fun U => ?_
  have hn : normSqState (before P E U) = 1 := by
    rw [before,applyGateList_normSq _ (proper _ _),ketZero_normSq]
  calc
    _ ≤ ∑ e, weight E e (before P E U) * C := by
      refine sum_le_sum fun e _ => ?_
      rcases (weight_nonneg E e (before P E U)).eq_or_lt with hw | hw
      · rw [←hw,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hb U e hw) hw.le
    _ = C := by rw [←sum_mul,weight_sum E _ hn,one_mul]

end Cut

end
end Paper.ReviewSlide
