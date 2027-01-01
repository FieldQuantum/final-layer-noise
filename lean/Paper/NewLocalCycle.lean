import Paper.NewLocal

/-!
# SM 919–940, the four-layer recurrence at the original interpolation rate

Use the sharper per-update charge in the logarithmic inequality with
the original α unchanged. Its correction is then bounded above by the
displayed d⁻¹² correction. The last incomplete cycle is counted once.
-/
set_option autoImplicit false
namespace Paper.NewLocal
open Finset Real FinalLayer
open Paper.Circuit Paper.FixedInterfaces Paper.CycleCircuit Paper.CoarseGrid
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.LocalEstimateConcrete
open Paper.ReviewSlide Paper.ReviewSlide.Box
open Paper.ArxivLocalScale (originalAlpha original_eq)
open Paper.CycleCircuit.Local (threshold log_upper)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

/-- SM 919–926. The number of added sites and the number of new
components use their own uniform boundary constants. -/
theorem four_period (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    (B : Box L d K) {s : ℕ} (hs : d/2 ≤ s) (ht : s+4 ≤ d) :
    let α := originalAlpha d
    log (B.scheduledMass σ (s+4)) ≤
      (1-α)*log (B.scheduledMass σ s) + (768*B.b*d:ℝ)*log (4/3) +
        α*((1+192*B.b*d:ℝ)*log 2 + (2*B.sites.card:ℝ)*log (1+((d:ℝ)^12)⁻¹)) := by
  rw [original_eq]
  dsimp only
  obtain ⟨r,hxs,hg,he,_,h₁,h₂,h₃⟩ := B.scheduledData hσ h hs ht
  have heq : B.scheduledMass σ (s+4) = strictExtendLaw r (B.scheduledLaw σ s) (fun _ => 1) := by
    rw [scheduledMass,B.scheduledLaw_step σ hs,strictExtendLaw,hxs,hg,he,propagate_eq_evalList]
  have hv : 0 < strictExtendLaw r (B.scheduledLaw σ s) (fun _ => 1) :=
    heq ▸ B.scheduledMass_pos σ (s+4)
  have hc := explicit_log (B.scheduledGenerated σ s) r h.pos
    (by linarith only [h.half])
    (show forwardAlpha d*(2*forwardT d) = log (5/4)/4 by rw [mul_left_comm,h.scale]; ring)
    (B.scheduledMass_pos σ s) hv
  rw [← heq] at hc
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  have hx : exp (-(2*forwardT d)) ≤ ((d:ℝ)^12)⁻¹ := by
    rw [← t_choice hd, exp_le_exp]
    have hp : 0 ≤ forwardT d :=
      mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hd))
    linarith only [hp]
  refine hc.trans (add_le_add (add_le_add le_rfl ?_)
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h.pos.le))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (log_nonneg (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (log_nonneg (by norm_num))
  exact mul_le_mul (by exact_mod_cast h₃) (log_le_log (by positivity) (add_le_add le_rfl hx))
    (log_nonneg (le_add_of_nonneg_right (exp_pos _).le)) (by positivity)

/-- The part independent of the boundary remains proportional to α. -/
theorem original_step (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (h : Regime L d K) (B : Box L d K) {s : ℕ} (hs : d/2 ≤ s) (ht : s+4 ≤ d) :
    let α := originalAlpha d
    log (B.scheduledMass σ (s+4)) ≤
      (1-α)*log (B.scheduledMass σ s) + (960*B.b*d+57601*α) := by
  have hc := four_period hσ h B hs ht
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (le_trans (by decide : 1 ≤ 16) h.hd)
  have h₂ := (correction_small hd (B.sites_size h) h.small).trans
    (div_le_self (by norm_num) h₁)
  have h₃ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₄ := mul_le_of_le_one_right (by positivity : 0 ≤ (1+192*B.b*d:ℝ)) h₃
  have h₅ := mul_le_of_le_one_left (by positivity : 0 ≤ (192*B.b*d:ℝ))
    h.upper
  have h₆ := mul_le_of_le_one_right (by positivity : 0 ≤ (768*B.b*d:ℝ)) log_upper
  have h₇ := mul_le_mul_of_nonneg_left (add_le_add h₄ h₂) h.pos.le
  rw [original_eq] at hc ⊢
  dsimp only at hc ⊢
  linarith only [hc,h₅,h₆,h₇]

/-- SM 928–937. Iterate over exactly the complete groups, retaining
the finite geometric sum and its closed form before the exponential bound. -/
theorem original_cycles (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (h : Regime L d K) (B : Box L d K) :
    let α := originalAlpha d
    let r := cycles d
    let β := (960*B.b*d+57601*α : ℝ)
    let Z := fun s => log (B.scheduledMass σ s)
    let G := (1-α)^r * Z (d/2) + β * ∑ j ∈ range r, (1-α)^j
    Z (d/2+4*r) ≤ G ∧
    G = (1-α)^r * ((B.region (d/2)).card * log (4/3)) + β*((1-(1-α)^r)/α) ∧
    G ≤ exp (-α*r)*(B.sites.card*log (4/3)) + 960*B.b*d/α + 57601 := by
  intro α r β Z G
  have ha : 0 < α := by unfold α; rw [original_eq]; exact h.pos
  have ha' : α ≤ 1 := by unfold α; rw [original_eq]; exact h.upper
  have hb : 0 ≤ β := by unfold β; positivity
  let z := fun j => Z (d/2+4*j)
  have hs : ∀ j < r, z (j+1) ≤ (1-α)*z j + β := by
    intro j hj
    unfold r cycles at hj
    unfold z
    rw [show d/2+4*(j+1) = d/2+4*j+4 by omega]
    exact original_step hσ hd h B (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [z,Nat.mul_zero,Nat.add_zero] using geom_iterate ha ha' z r hs
  · unfold G Z
    rw [geom_closed ha, B.scheduledInitial_log]
  have h₀ : 0 ≤ Z (d/2) := by
    unfold Z
    rw [B.scheduledInitial_log]
    exact mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have h₁ : (1-α)^r ≤ exp (-α*r) := by
    rw [mul_comm (-α),exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ha') (by linarith only [add_one_le_exp (-α)]) _
  have h₂ : β * (∑ j ∈ range r, (1-α)^j) ≤ β/α := by
    rw [geom_closed ha, mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hb
      (sub_le_self _ (pow_nonneg (sub_nonneg.mpr ha') _))) ha.le
  rw [show β/α = 960*B.b*d/α + 57601 by
    unfold β
    rw [add_div, mul_div_cancel_right₀ _ ha.ne']] at h₂
  rw [add_assoc]
  exact add_le_add (mul_le_mul h₁ (B.scheduledInitial_le σ) h₀ (exp_pos _).le) h₂

/-- SM 938–940. Include the zero to three leftover layers while
keeping the same interpolation parameter and constant area cost. -/
theorem original_final (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (h : Regime L d K) (B : Box L d K) :
    let α := originalAlpha d
    log (B.scheduledMidpoint σ (B.scheduledSupport σ)) ≤ log (B.scheduledMass σ d) ∧
    log (B.scheduledMass σ d) ≤
      exp (-α*(cycles d:ℝ))*(B.sites.card*log (4/3)) + 1728*B.b*d/α + 57601 := by
  intro α
  refine ⟨log_le_log (B.scheduledMidpoint_pos _ _)
    (B.scheduledFinal_bound _ _ (B.scheduledSupport_region σ h)), ?_⟩
  have ha : 0 < α := by unfold α; rw [original_eq]; exact h.pos
  have ha' : α ≤ 1 := by unfold α; rw [original_eq]; exact h.upper
  have hr := B.scheduledRemainder_log σ h (s := d/2+4*cycles d) (t := d-(d/2+4*cycles d))
    (by omega) (by unfold cycles; omega)
  rw [show d/2+4*cycles d+(d-(d/2+4*cycles d)) = d by unfold cycles; omega] at hr
  have hc := original_cycles hσ hd h B
  have hcost : 960*B.b*d/α + 768*B.b*d ≤ 1728*B.b*d/α := by
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ ha]
    exact (mul_le_of_le_one_right (by positivity) ha').trans_eq (by ring)
  exact hr.trans ((add_le_add (hc.1.trans hc.2.2) le_rfl).trans (by
    linarith only [hcost]))

end
end Paper.NewLocal
