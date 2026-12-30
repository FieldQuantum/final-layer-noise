import Paper.ReviewS8squareCyclicPayoff

/-!
# Averaging the pathwise charge bound over all coin histories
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

private theorem weighted_coin_sum (es : List Edge) (H : Labels) (f : GroupBranch → ℝ) {c : ℝ}
    (hf : ∀ b ∈ Coins.paths [] es H, f b ≤ c) :
    ((Coins.paths [] es H).map fun b => b.w * f b).sum ≤ c := by
  have hs (xs : List GroupBranch) (hx : ∀ b ∈ xs, b ∈ Coins.paths [] es H) :
      (xs.map fun b => b.w * f b).sum ≤ (xs.map (·.w)).sum*c := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      have hb := hx b List.mem_cons_self
      have hp : 0 ≤ b.w := by rw [Coins.probability hb]; positivity
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hf b hb) hp)
        (ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)))
  simpa only [Coins.normalized,one_mul] using hs (Coins.paths [] es H) (fun _ h => h)

/-- Apply the per-record estimate under the actual fair coin law. The proof also
covers zero-mass midpoint labels, without dividing by their mass. -/
theorem history_mass (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.scheduledRestricted σ U ≤ B.scheduledMidpoint σ U * (4/5:ℝ)^((1/512:ℝ)*d*B.k) := by
  rw [B.scheduledRestricted_exact,scheduledMidpoint,sum_mul]
  refine sum_le_sum fun H hH => ?_
  change B.scheduledMiddle σ U H * _ ≤ B.scheduledMiddle σ U H * _
  have hn : 0 ≤ B.scheduledMiddle σ U H :=
    flowList_nonneg _ (fun _ _ => seedPts_nonneg _ _ _) _ hH
  rcases hn.eq_or_lt with hz|hp
  · rw [←hz,zero_mul,zero_mul]
  obtain ⟨A,hA,a,ha,hcur⟩ := B.middle_source σ
    (hu.trans (image_subset_image (B.allowed_sub h))) (mem_powerset.mp hH) hp
  subst H
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  simp_rw [mul_assoc (GroupBranch.w _)]
  exact weighted_coin_sum _ _ (fun b =>
    (4/5:ℝ)^Coins.changes (B.scheduledLow σ) b * if B.reaches b.cur then 1 else 0)
    (fun _ hb => B.coin_payoff hσ h (hA.trans hu) ha hb)


end
end Paper.ReviewSlide.Box
