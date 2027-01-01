import Paper.ReviewSlideCyclicPointwise
import Paper.ReviewSlideCyclicSplit
import Paper.ReviewS8squareCyclicAverage
import Paper.ReviewS8squareCyclicMidpoint

/-!
# Conditioning, midpoint mass and the backward constraint in one physical estimate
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

open Paper.ReviewSlide.Cut (weight weight_nonneg weight_sum)
open Projector (branch before Table)
open Paper.SpecialUnitary
open scoped ComplexOrder

namespace Setup
variable (S : Setup σ L d K r) (M : Finset (Site L))

def constrained :=
  ∏ i, ((2:ℝ)^((S.plan.box i).scheduledJ σ).card *
    (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ))

def middleBound :=
  ∏ i, ((2:ℝ)^((S.plan.box i).scheduledJ σ).card *
    ((S.plan.box i).scheduledMidpoint σ ((S.plan.box i).scheduledSupport σ) *
      (4/5:ℝ)^((1/512:ℝ)*d*(S.plan.box i).k)))

/-- The positive midpoint term and the forced-disagreement cost arise
from the two segments of the same scheduled histories. -/
theorem constrained_le : S.constrained ≤ S.middleBound := by
  refine prod_le_prod (fun i _ => mul_nonneg (by positivity) (restricted_nonneg _ _ _)) ?_
  intro i _
  exact mul_le_mul_of_nonneg_left ((S.plan.box i).history_mass S.cyclic S.plan.regime _
    ((S.plan.box i).scheduledSupport_sub σ)) (by positivity)

theorem mixed_chain (h : Nonempty S.cut.Wire)
    {ρ : Mat (ShellCut.Register S.cut.Wire S.cut.Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ a : S.cut.Pattern M, ∑ q, S.coeff M h a q *
      (ρ * ShellCut.jointPauli q (S.cut.sign M a)).trace.re ^ 2) ≤ S.constrained ∧
    S.constrained ≤ S.middleBound :=
  ⟨S.mixed_input M h hρ ht,S.constrained_le⟩

theorem midpoint (hd : threshold ≤ d) (i : Fin r) :
    let B := S.plan.box i
    log (B.scheduledMidpoint σ (B.scheduledSupport σ)) ≤
      (B.sites.card:ℝ) * exp (-(areaExponent d)) + 250000*(1+B.b*d*log (d:ℝ)) ∧
    (B.sites.card:ℝ) * exp (-(areaExponent d)) + 250000*(1+B.b*d*log (d:ℝ)) ≤
      280000*(1+B.b*d*log (d:ℝ)) :=
  (S.plan.box i).scheduledMidpoint_estimate S.cyclic S.plan.regime hd _
    ((S.plan.box i).scheduledSupport_region σ S.plan.regime)

def conditionalFirst (U : Table σ L d) (e : ↥(M \ S.plan.region) → Bool) :=
  ∫ W, Slice.mean (univ.filter (S.plan.keep M))
    (branch S.cut (M \ S.plan.region) (S.plan.kept M) e U W) ∂circuitHaar (Index σ L d)

def conditionalSecond (U : Table σ L d) (e : ↥(M \ S.plan.region) → Bool) :=
  Slice.moment (circuitHaar (Index σ L d)) (univ.filter (S.plan.keep M))
    (branch S.cut (M \ S.plan.region) (S.plan.kept M) e U)

/-- The moment bound applies inside the exterior average. -/
theorem conditional_chain (U : Table σ L d) (e : ↥(M \ S.plan.region) → Bool)
    (hp : 0 < weight (M \ S.plan.region) e (before S.cut (M \ S.plan.region) U)) :
    S.conditionalFirst M U e ≤ Real.sqrt (S.conditionalSecond M U e) ∧
    S.conditionalSecond M U e ≤ S.constrained ∧
    S.constrained ≤ S.middleBound :=
  ⟨Slice.mean_sqrt _ _ (Projector.branch_continuous S.cut _ _ e U),
    S.conditional_moment M _ e U disjoint_sdiff_self_left hp,S.constrained_le⟩

/-- Equality between the actual physical expectation and the iterated
Born and Haar averages of the conditional projected density. -/
theorem integrated (W : Site L → Gate Qubit) :
    (∫ G, familyL1 S.plan.box M (measurement σ L d W G) ∂productHaar (Index σ L d)) =
      ∫ U, ∑ e, weight (M \ S.plan.region) e (before S.cut (M \ S.plan.region) U) *
        S.conditionalFirst M U e ∂circuitHaar (Index σ L d) := by
  simp_rw [← S.plan.projectionL1_eq]
  rw [(S.physical_projection M W).2,← (S.averaged_projection M).2]
  simp_rw [born,Record.projection_score]
  exact Projector.averaged S.cut _ _ _ disjoint_sdiff_self_left inter_subset_left

/-- The chain with the square root taken separately at each record. -/
theorem physical_steps (W : Site L → Gate Qubit) (hd : threshold ≤ d) :
    let a := ∫ U, ∑ e, weight (M \ S.plan.region) e (before S.cut (M \ S.plan.region) U) *
      Real.sqrt (S.conditionalSecond M U e) ∂circuitHaar (Index σ L d)
    (∫ G, familyL1 S.plan.box M (measurement σ L d W G) ∂productHaar (Index σ L d)) ≤ a ∧
    a ≤ ∏ i, (S.plan.box i).scheduledAmplitude σ ∧
    (∏ i, (S.plan.box i).scheduledAmplitude σ) ≤ ∏ i, boxCost (S.plan.box i) := by
  intro a
  let E := M \ S.plan.region
  let C := ∏ i, (S.plan.box i).scheduledAmplitude σ
  refine ⟨?_,?_,prod_le_prod (fun _ _ => amplitude_nonneg _ _)
    (fun i _ => amplitude_le S.cyclic (S.plan.box i) S.plan.regime hd)⟩
  · simp_rw [← S.plan.projectionL1_eq]
    rw [(S.physical_projection M W).2,← (S.averaged_projection M).2]
    simp_rw [born,Record.projection_score]
    exact Projector.average_bound S.cut _ _ _ disjoint_sdiff_self_left inter_subset_left
  · have hv : (∫ _U, C ∂circuitHaar (Index σ L d)) = C := by simp
    refine le_trans ?_ hv.le
    refine integral_mono (integrable_finset_sum _ fun e _ =>
      Projector.moment_int S.cut E (S.plan.kept M) (univ.filter (S.plan.keep M))
        disjoint_sdiff_self_left e) (integrable_const _) fun U => ?_
    have hn : normSqState (before S.cut E U) = 1 := by
      rw [before,applyGateList_normSq _ (Projector.proper _ _),ketZero_normSq]
    calc
      _ ≤ ∑ e, weight E e (before S.cut E U) * C := by
        refine sum_le_sum fun e _ => ?_
        rcases (weight_nonneg E e (before S.cut E U)).eq_or_lt with hw | hw
        · rw [←hw,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left
          (S.conditional_sqrt M E e U disjoint_sdiff_self_left hw) hw.le
      _ = C := by rw [←sum_mul,weight_sum E _ hn,one_mul]

end Setup

end
end Paper.ReviewSlideCyclic
