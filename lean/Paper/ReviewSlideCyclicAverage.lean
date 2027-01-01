import Paper.ReviewSlideCyclicBranch

/-!
# Integrating the conditional law over independent terminal Haar gates
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

namespace Projector
open Paper.ReviewSlide.Cut (Circuit pull pull_cons outside_pull weight weight_pull joint joint_weight joint_pull
  conditional conditional_state conditional_scale conditional_trace projector pull_matrix Represents weight_trace)

open Paper.ReviewSlide.Cut (weight_nonneg weight_sum score continuous_joint continuous_score sqrt_int)

variable (P : ShellCut.Cut σ L d) (E R : Finset (Site L)) (A : Finset (Finset ↥R))

theorem averaged (he : Disjoint E P.region) (hr : R ⊆ P.allowed) :
    (∫ U, score E R A (state σ L d U) ∂circuitHaar (Index σ L d)) =
    ∫ U, ∑ e, weight E e (before P E U) *
      ∫ W, Slice.mean A (branch P E R e U W) ∂circuitHaar (Index σ L d)
        ∂circuitHaar (Index σ L d) := by
  rw [resampled P E R A he hr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  unfold Paper.ReviewSlide.Cut.score
  have hi (e) : Integrable (fun W => Slice.mean A (branch P E R e U W))
      (circuitHaar (Index σ L d)) := (Slice.continuous_mean A
    (branch_continuous P E R e U)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [factor P E R he,Slice.mean_scale _ _ (weight_nonneg _ _ _)]
  rw [integral_finset_sum _ (fun e _ => (hi e).const_mul _)]
  simp_rw [integral_const_mul]

theorem moment_int (he : Disjoint E P.region) (e : ↥E → Bool) :
    Integrable (fun U => weight E e (before P E U) *
      Real.sqrt (Slice.moment (circuitHaar (Index σ L d)) A (branch P E R e U)))
      (circuitHaar (Index σ L d)) := by
  let f := fun U W z => joint E e R z (after P E U W)
  let μ := circuitHaar (Index σ L d)
  have hi (S) : Integrable (fun t : Table σ L d × Table σ L d => walsh (f t.1 t.2) S ^ 2) (μ.prod μ) :=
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
    (∫ U, score E R A (state σ L d U) ∂circuitHaar (Index σ L d)) ≤
    ∫ U, ∑ e, weight E e (before P E U) *
      Real.sqrt (Slice.moment (circuitHaar (Index σ L d)) A (branch P E R e U))
        ∂circuitHaar (Index σ L d) := by
  have hi := (continuous_score E R A (continuous_after P E)).integrable_of_hasCompactSupport
    (μ := (circuitHaar (Index σ L d)).prod (circuitHaar (Index σ L d)))
    (HasCompactSupport.of_compactSpace _)
  rw [resampled P E R A he hr]
  refine integral_mono hi.integral_prod_left (integrable_finset_sum _ fun e _ =>
    moment_int P E R A he e) (fun U => ?_)
  change (∫ W, score E R A (after P E U W) ∂circuitHaar (Index σ L d)) ≤ _
  have hj (e) : Integrable (fun W => Slice.mean A (branch P E R e U W))
      (circuitHaar (Index σ L d)) := (Slice.continuous_mean A
    (branch_continuous P E R e U)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold Paper.ReviewSlide.Cut.score
  simp_rw [factor P E R he,Slice.mean_scale _ _ (weight_nonneg _ _ _)]
  rw [integral_finset_sum _ (fun e _ => (hj e).const_mul _)]
  refine sum_le_sum fun e _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (Slice.mean_sqrt _ A (branch_continuous P E R e U)) (weight_nonneg _ _ _)

theorem uniform_bound (he : Disjoint E P.region) (hr : R ⊆ P.allowed) {C : ℝ}
    (hb : ∀ U e, 0 < weight E e (before P E U) →
      Real.sqrt (Slice.moment (circuitHaar (Index σ L d)) A (branch P E R e U)) ≤ C) :
    (∫ U, score E R A (state σ L d U) ∂circuitHaar (Index σ L d)) ≤ C := by
  refine (average_bound P E R A he hr).trans ?_
  have h : (∫ _U, C ∂circuitHaar (Index σ L d)) = C := by simp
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


end Projector

end
end Paper.ReviewSlideCyclic
