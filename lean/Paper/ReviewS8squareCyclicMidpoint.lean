import Paper.ReviewS8squareCyclicEvents
import Paper.ReviewSlideMidpoint

/-!
# The four-layer recurrence and exact logarithmic midpoint estimate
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


open Paper.CycleCircuit.Local (log_upper)

theorem scheduledDual (σ : ℕ → Fin 4) (U : Labels) (hu : U ⊆ B.region d) :
    B.scheduledMidpoint σ U = ∑ S ∈ (B.region d).powerset,
      forwardCoeff (B.region d) (B.scheduledUpper σ d) S * (1/2:ℝ)^(S \ U).card := by
  have hs : B.region d ⊆ B.points :=
    image_subset_image (filter_subset _ _)
  have he : ∀ e ∈ (B.scheduledHigh σ), e.1 ∈ B.region d ∧ e.2 ∈ B.region d := by
    intro e he
    have he' := B.scheduledInside σ d e (List.mem_reverse.mp he)
    exact ⟨he'.1,he'.2.1⟩
  rw [scheduledMidpoint,drop_inactive hu hs (B.scheduledHigh σ) he]
  exact duality hu (B.scheduledUpper σ d) (B.scheduledInside σ d)


theorem scheduledFinal_bound (σ : ℕ → Fin 4) (U : Labels) (hu : U ⊆ B.region d) : B.scheduledMidpoint σ U ≤ B.scheduledMass σ d := by
  rw [B.scheduledDual σ U hu,B.scheduledMass_sum]
  exact sum_le_sum fun S hs =>
    mul_le_of_le_one_right (forward_cap _ (B.scheduledInside σ d) S hs).1 (pow_le_one₀ (by norm_num) (by norm_num))

theorem scheduledFourPeriod {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) {s : ℕ} (hs : d/2 ≤ s) (ht : s+4 ≤ d)
    (ha : 2*forwardAlpha d < 1) :
    log (B.scheduledMass σ (s+4)) ≤
      (1-2*forwardAlpha d)*log (B.scheduledMass σ s) + (768*B.b*d:ℝ)*log (4/3) +
        2*forwardAlpha d*((1+192*B.b*d:ℝ)*log 2 +
          (2*B.sites.card:ℝ)*log (1+((d:ℝ)^12)⁻¹)) := by
  obtain ⟨r,hxs,hg,he,_,h₁,h₂,h₃⟩ := B.scheduledData hσ h hs ht
  have heq : B.scheduledMass σ (s+4) = strictExtendLaw r (B.scheduledLaw σ s) (fun _ => 1) := by
    rw [scheduledMass,B.scheduledLaw_step σ hs,strictExtendLaw,hxs,hg,he,propagate_eq_evalList]
  have ha' : 0 < 2*forwardAlpha d := mul_pos (by norm_num) h.pos
  have hv : 0 < strictExtendLaw r (B.scheduledLaw σ s) (fun _ => 1) := heq ▸ B.scheduledMass_pos σ (s+4)
  have hc := explicit_log (B.scheduledGenerated σ s) r ha' ha
    (show 2*forwardAlpha d*forwardT d = log (5/4)/4 by rw [mul_assoc,h.scale]; ring)
    (B.scheduledMass_pos σ s) hv
  rw [← heq,t_choice (le_trans (by decide) h.hd)] at hc
  refine hc.trans (add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) ha'.le))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (log_nonneg (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (log_nonneg (by norm_num))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₃)
    (log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem scheduledStep {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) (hd : threshold ≤ d) {s : ℕ}
    (hs : d/2 ≤ s) (ht : s+4 ≤ d) :
    log (B.scheduledMass σ (s+4)) ≤
      (1-2*forwardAlpha d)*log (B.scheduledMass σ s) + stepCost B.b d := by
  refine (B.scheduledFourPeriod hσ h hs ht (alpha_strict hd)).trans ?_
  have h₁ := h.hd
  have h₂ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h₃ : (2 * B.sites.card:ℝ)*log (1+((d:ℝ)^12)⁻¹) ≤ 57600 :=
    (correction_small hd (B.sites_size h) h.small).trans
      (div_le_self (by norm_num) h₂)
  have h₄ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₅ := mul_le_of_le_one_right (by positivity : 0 ≤ (1+192*B.b*d:ℝ)) h₄
  have h₆ : 2*forwardAlpha d*(192*B.b*d:ℝ) ≤ 192*B.b*d :=
    mul_le_of_le_one_left (by positivity) h.half
  have h₇ := mul_le_of_le_one_right (by positivity : 0 ≤ (768*B.b*d:ℝ)) log_upper
  have h₈ := mul_le_mul_of_nonneg_left (add_le_add h₅ h₃)
    (mul_nonneg (by norm_num) h.pos.le : 0 ≤ 2*forwardAlpha d)
  unfold stepCost
  linarith

theorem scheduledCycles_log {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) (hd : threshold ≤ d) :
    log (B.scheduledMass σ (d/2+4*cycles d)) ≤
      exp (-(2*forwardAlpha d)*(cycles d:ℝ)) * (B.sites.card*log (4/3)) +
        stepCost B.b d / (2*forwardAlpha d) := by
  let z := fun n : ℕ => log (B.scheduledMass σ (d/2+4*n))
  have ha : 0 < 2*forwardAlpha d := mul_pos (by norm_num) h.pos
  have hb : 0 ≤ stepCost B.b d := by unfold stepCost; positivity
  have hinit : z 0 = log (B.scheduledMass σ (d/2)) := by simp [z]
  have h₀ : 0 ≤ z 0 := by
    rw [hinit,B.scheduledInitial_log]
    exact mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have hs : ∀ j < cycles d, z (j+1) ≤ (1-2*forwardAlpha d)*z j + stepCost B.b d := by
    intro j hj
    unfold cycles at hj
    unfold z
    rw [show d/2+4*(j+1) = d/2+4*j+4 by omega]
    exact B.scheduledStep hσ h hd (by omega) (by omega)
  refine (log_iterate ha h.half hb z h₀ _ hs).trans ?_
  rw [hinit]
  exact add_le_add (mul_le_mul_of_nonneg_left (B.scheduledInitial_le σ) (exp_pos _).le) le_rfl

theorem scheduledFinal_log {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) (hd : threshold ≤ d) :
    log (B.scheduledMass σ d) ≤ (B.sites.card:ℝ)*exp (-(areaExponent d)) +
      250000*(1+B.b*d*log (d:ℝ)) := by
  have ha : 0 < 2*forwardAlpha d := mul_pos (by norm_num) h.pos
  have hr := B.scheduledRemainder_log σ h (s := d/2+4*cycles d) (t := d-(d/2+4*cycles d))
    (by omega) (by unfold cycles; omega)
  rw [show d/2+4*cycles d+(d-(d/2+4*cycles d)) = d by unfold cycles; omega] at hr
  have hlead : exp (-(2*forwardAlpha d)*(cycles d:ℝ)) * (B.sites.card*log (4/3)) ≤
      (B.sites.card:ℝ)*exp (-(areaExponent d)) := by
    rw [mul_comm (B.sites.card:ℝ) (exp _),neg_mul]
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (exponent_ge hd)))
      (mul_le_of_le_one_right (by positivity) log_upper)
      (mul_nonneg (by positivity) (log_nonneg (by norm_num))) (exp_pos _).le
  have hcost : stepCost B.b d / (2*forwardAlpha d) ≤
      230400 * B.b*d*log (d:ℝ) + 57601 := by
    rw [stepCost,add_div,mul_div_cancel_left₀ _ ha.ne',div_eq_mul_inv]
    refine add_le_add ?_ le_rfl
    exact (mul_le_mul_of_nonneg_left (alpha_inverse hd)
      (by positivity : 0 ≤ 960 * (B.b:ℝ)*d)).trans_eq (by ring)
  have hl : 1 ≤ log (d:ℝ) := by linarith [log_large hd]
  have hbd : 0 ≤ (B.b:ℝ)*d := by positivity
  linarith [B.scheduledCycles_log hσ h hd,mul_le_mul_of_nonneg_left hl hbd]


/-- The constants are absolute and independent of the rectangle, area and block width. -/
theorem scheduledMidpoint_estimate {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ)
    (h : Regime L d K) (hd : threshold ≤ d) (U : Labels) (hu : U ⊆ B.region d) :
    log (B.scheduledMidpoint σ U) ≤ (B.sites.card:ℝ)*exp (-(areaExponent d)) +
      250000*(1+B.b*d*log (d:ℝ)) ∧
    (B.sites.card:ℝ)*exp (-(areaExponent d)) + 250000*(1+B.b*d*log (d:ℝ)) ≤
      280000*(1+B.b*d*log (d:ℝ)) := by
  refine ⟨(log_le_log (B.scheduledMidpoint_pos σ U) (B.scheduledFinal_bound σ U hu)).trans (B.scheduledFinal_log hσ h hd),?_⟩
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  have hv : (B.sites.card:ℝ) ≤ (120*d*K:ℝ)^2 := by exact_mod_cast B.sites_size h
  have h₁ := mul_le_mul_of_nonneg_right (hv.trans (geometry_scale hd h.small))
    (exp_pos (-(areaExponent d))).le
  linarith [area_small hd,show 0 ≤ (B.b:ℝ)*d*log (d:ℝ) by positivity]



end
end Paper.ReviewSlide.Box
