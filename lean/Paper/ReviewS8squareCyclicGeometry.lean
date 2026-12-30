import Paper.ReviewS8squareCyclicSchedule
import Paper.ReviewS8squareCyclicBackward

/-!
# Joint forward and backward bound for any fixed cyclic order
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {L d K : ℕ} (B : Box L d K)


variable {σ : ℕ → Fin 4}

theorem scheduledSequence_split (σ : ℕ → Fin 4) :
    B.scheduledSequence σ = B.scheduledHigh σ ++ B.scheduledLow σ := by
  unfold scheduledSequence scheduledHigh scheduledLow
  rw [← List.reverse_append]
  congr 1
  have h := ReviewS8squareCyclic.forwardLayersPts_add σ B.sites B.wall d 0 (d/2) (d-d/2)
  rw [show d/2 + (d-d/2) = d by omega, Nat.zero_add] at h
  exact h

theorem scheduledPaths (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    ∃ p : MarkedHistories (B.scheduledMidpoint σ U) (B.scheduledRestricted σ U),
      p.d = d ∧ p.k = B.k ∧ p.n = d / 8 := by
  unfold scheduledRestricted
  rw [B.scheduledSequence_split σ]
  exact ReviewS8squareCyclic.concrete_backward_paths hσ h.hd h.hK h.hN B.hr B.hc
    B.hrM B.hcM B.occupied B.sub (B.k_le h) B.boundary B.empty U hu

theorem scheduledFraction (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.scheduledRestricted σ U ≤ B.scheduledMidpoint σ U * exp (-penalty (d/8) B.k) := by
  obtain ⟨p,_,hk,hn⟩ := B.scheduledPaths hσ h U hu
  rw [←hk,←hn]
  refine p.branch.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right p.norm (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (history_decay p.size p.n (p.path a)) (p.pos a)

theorem scheduledRestricted_le (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.scheduledRestricted σ U ≤ exp (forwardCostBound B.b d K - penalty (d/8) B.k) := by
  obtain ⟨sched,ha,_,hs⟩ := B.scheduledSchedule hσ h U hu
  have hc := collision sched (by rw [ha]; exact h.half)
  rw [sub_eq_add_neg,exp_add]
  exact (B.scheduledFraction hσ h U hu).trans
    (mul_le_mul_of_nonneg_right (hc.trans (exp_le_exp.mpr hs)) (exp_pos _).le)


end
end Paper.ReviewSlide.Box
