import Paper.ArxivLocalInterfaceExchange
import Paper.ArxivLocalInterfaceHistory
import Paper.ArxivLocalScale
import Paper.ReviewSlideCyclicPath

/-!
# SM S3, local suppression with the original charging constants

The common cut and the physical integral are those of V2. For the midpoint
we take the schedule with α = log(5/4)/(96 log d). The history penalty is
obtained from the modulo-three construction and the eight-charge rule.
-/

set_option autoImplicit false
namespace Paper.ArxivLocalInterface
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.CycleCircuit Paper.SpecialUnitary
open Paper.FixedInterfaces Paper.ReviewSlide
open Paper.CycleCircuit.Local (threshold log_lower)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

theorem original_schedule (B : Box L d K) (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) :
    let Z := B.scheduledMidpoint σ (B.scheduledSupport σ)
    ∃ q : StrictSchedule Z, q.α = ArxivLocalScale.originalAlpha d ∧
      q.groups = Box.cycles d ∧ log Z ≤ strictForwardCost (strictScheduleForward q) ∧
      strictForwardCost (strictScheduleForward q) ≤ ReviewSlide.forwardCostBound B.b d K := by
  obtain ⟨q, ha, hg, hc⟩ := B.scheduledSchedule hσ h _ (B.scheduledSupport_sub σ)
  refine ⟨q, ha.trans (ArxivLocalScale.original_eq d).symm, hg, ?_, hc⟩
  exact (log_le_iff_le_exp (B.scheduledMidpoint_pos σ _)).mpr
    (strict_forward_collision (strictScheduleForward q))

/-- SM 1028–1032, with c = 1/2304 before taking the square root.
Only the positive midpoint mass occurs inside a log. -/
theorem amplitude_bound (B : Box L d K) (hσ : DepthGeometry.Cyclic σ)
    (h : Regime L d K) (hd : threshold ≤ d) :
    B.scheduledAmplitude σ ≤ boxCost B := by
  have hl := constrained_mass B hσ h _ (B.scheduledSupport_sub σ) (Or.inl rfl)
  have hz := B.scheduledMidpoint_pos σ (B.scheduledSupport σ)
  obtain ⟨_, _, _, hz', hf⟩ := original_schedule B hσ h
  have hj : ((B.scheduledJ σ).card:ℝ) ≤ CoarseGrid.idleBound B.b d :=
    Nat.cast_le.mpr (B.scheduledJ_le hσ h)
  have hJ := mul_le_mul_of_nonneg_right hj (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hpen := mul_le_mul_of_nonneg_left log_lower (by positivity : 0 ≤ (d:ℝ)*B.k)
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [ReviewSlideCyclic.amplitude_sq]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  have hp : (2:ℝ)^(B.scheduledJ σ).card = exp ((B.scheduledJ σ).card * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num)]
  rw [hp, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4/5),
    show (4:ℝ)/5 = (5/4)⁻¹ by norm_num, log_inv, ← exp_log hz, ← exp_add, ← exp_add,
    sq, ← exp_add, exp_le_exp]
  linarith only [hz'.trans hf, hJ, hpen, ReviewSlide.overhead hd h.small B.b]

/-- SM 1085–1090. One exterior average for every finite number of boxes. -/
theorem family (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hK : 1 ≤ K) (hs : 9*K^2 ≤ d) (hN : 1 ≤ ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (R : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement σ L d R S)) (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d R S) ∂productHaar (Index σ L d)) ≤
      ∏ i, (B i).scheduledAmplitude σ ∧
    (∏ i, (B i).scheduledAmplitude σ) ≤ ∏ i, boxCost (B i) := by
  let T : ReviewSlideCyclic.Setup σ L d K r :=
    ⟨⟨regime hd hK hs hN, B, hsep⟩, hσ⟩
  obtain ⟨hi, he⟩ := T.physical_mass M R
  exact ⟨hi, he, prod_le_prod (fun i _ => ReviewSlideCyclic.amplitude_nonneg (B i) σ)
    (fun i _ => amplitude_bound (B i) hσ T.plan.regime hd)⟩

end
end Paper.ArxivLocalInterface
