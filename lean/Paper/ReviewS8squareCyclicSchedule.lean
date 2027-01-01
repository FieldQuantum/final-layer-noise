import Paper.ReviewS8squareCyclicTerminal

/-!
# The forward schedule for an arbitrary fixed permutation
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


/-- The assembled schedule uses the actual gate occurrences in each complete period.
The tail estimate also covers every subset of the allowed sites. -/
theorem scheduledSchedule {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    ∃ q : StrictSchedule (B.scheduledMidpoint σ U),
      q.α = forwardAlpha d ∧ q.groups = (d-d/2)/4 ∧
      strictForwardCost (strictScheduleForward q) ≤ forwardCostBound B.b d K := by
  let steps := (d-d/2)/4
  let time (j : ℕ) := d/2+4*j
  have ha := h.pos
  have hl : 0 ≤ log (4/3:ℝ) := log_nonneg (by norm_num)
  have hB : 0 ≤ forwardRoundB B.b d K := by
    unfold forwardRoundB
    positivity
  refine ⟨{
    α := forwardAlpha d
    B := forwardRoundB B.b d K
    t := forwardT d
    initial := (120 * d * K : ℝ) ^ 2 * log (4/3)
    extra := (1060 * B.b * d : ℝ) * log (4/3)
    groups := steps
    V := fun j => B.region (time j)
    law := fun j => B.scheduledLaw σ (time j)
    alpha_pos := ha
    alpha_le := h.upper
    scale := h.scale
    initial_nn := mul_nonneg (sq_nonneg _) hl
    overhead_nn := hB
    first := by
      change B.scheduledMass σ (d/2) ≤ _
      rw [← log_le_iff_le_exp (B.scheduledMass_pos σ _)]
      exact (B.scheduledInitial_le σ).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast B.sites_size h) hl)
    rounds := fun j hj => by
      have hs : d/2 ≤ time j := Nat.le_add_right _ _
      have ht : time j+4 ≤ d := by unfold steps at hj; unfold time; omega
      obtain ⟨r,hxs,hg,he,_,h₁,h₂,h₃⟩ := B.scheduledData hσ h hs ht
      refine ⟨B.scheduledGenerated σ _, r, B.scheduledRoundCost h r h₁ h₂ h₃, ?_⟩
      funext f
      rw [show time (j+1) = time j+4 by unfold time; omega,
        B.scheduledLaw_step σ hs,strictExtendLaw,hxs,hg,he,propagate_eq_evalList]
    terminal := B.scheduledTerminal σ h (s := time steps) (Nat.le_add_right _ _)
      (by unfold time steps; omega) (by unfold time steps; omega) U hu
  }, rfl, rfl, ?_⟩
  simp only [strictForwardCost,strictScheduleForward,forwardCostBound]
  have hg : ((d/8:ℕ):ℝ) ≤ (steps:ℝ) := by exact_mod_cast (by unfold steps; omega : d/8 ≤ steps)
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr ha.le)))
      (mul_nonneg (sq_nonneg _) hl)) le_rfl)


end
end Paper.ReviewSlide.Box
