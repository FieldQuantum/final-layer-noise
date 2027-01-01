import Paper.ShellJointStopPotential

/-!
# Cost of a failed test

The discrete difference of log dominates the right-endpoint rectangle.
The difference of the linear part handles the quadratic part of the
population formula. Above the doubling threshold there are at most four
additional corner incidences per test.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real Paper.DepthGeometry Paper.DepthNumbers
noncomputable section

def population (ℓ t : ℝ) : ℝ := t + t^2/(4*(ℓ-3)^2)

theorem base_step {x ℓ s t : ℝ} (hx : 0 < x) (hℓ : 3 < ℓ)
    (hs : 0 < s) (ht : s ≤ t) :
    (population ℓ t - population ℓ s)/t ≤
      base (slope x ℓ) (t/x^2) - base (slope x ℓ) (s/x^2) := by
  have h₁ : 0 < ℓ-3 := sub_pos.mpr hℓ
  have h₂ : 0 < t := hs.trans_le ht
  have ha : (t-s)/t ≤ log t - log s := by
    have h := one_sub_inv_le_log_of_pos (div_pos h₂ hs)
    rw [inv_div,log_div h₂.ne' hs.ne'] at h
    rwa [sub_div,div_self h₂.ne']
  have hb : (t^2-s^2)/(4*(ℓ-3)^2*t) ≤ (t-s)/(2*(ℓ-3)^2) := by
    rw [show 4*(ℓ-3)^2*t = (2*(ℓ-3)^2)*(2*t) by ring, mul_comm _ (2*t),
      div_mul_eq_div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (t-s)]
  have he : (population ℓ t - population ℓ s)/t =
      (t-s)/t + (t^2-s^2)/(4*(ℓ-3)^2*t) := by
    unfold population
    field_simp
    ring
  have hf : base (slope x ℓ) (t/x^2) - base (slope x ℓ) (s/x^2) =
      log t - log s + (t-s)/(2*(ℓ-3)^2) := by
    unfold base slope
    rw [log_div h₂.ne' (by positivity), log_div hs.ne' (by positivity)]
    field_simp
    ring
  rw [he,hf]
  exact add_le_add ha hb

/-- The four extra incidences above the doubling threshold. -/
def corners (x : ℝ) := 4 / (3*4000000*x^2)

theorem corners_nonneg (x : ℝ) : 0 ≤ corners x := by unfold corners; positivity

theorem incidence_charge {x B t δ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (h₁ : B ≤ 2*δ) (h₂ : B ≤ δ+4) :
    B / (((rowAt x t).p:ℝ) * t) ≤ weight (t/x^2) * (δ/t) + corners x := by
  have hp : 0 < ((rowAt x t).p:ℝ) := price_pos _
  have he : weight (t/x^2) * (δ/t) =
      ((if t/x^2 < 4000000 then 2 else 1)*δ) / (((rowAt x t).p:ℝ) * t) := by
    have hw : weight (t/x^2) * ((rowAt x t).p:ℝ) =
        (if t/x^2 < 4000000 then 2 else 1) := weight_price _
    rw [← hw]
    field_simp
    ring
  rw [he]
  split
  next hlo =>
    exact (div_le_div_of_nonneg_right h₁ (by positivity)).trans
      (le_add_of_nonneg_right (corners_nonneg _))
  next hhi =>
    have hy := le_of_not_gt hhi
    have hc : 3*4000000*x^2 ≤ ((rowAt x t).p:ℝ)*t := by
      have ht' := (le_div_iff₀ (by positivity)).mp hy
      have hr : (3:ℝ) ≤ (rowAt x t).p := price_high hy
      linarith only [ht',mul_le_mul_of_nonneg_right hr ht.le]
    rw [one_mul]
    have h := div_le_div_of_nonneg_right h₂ (mul_pos hp ht).le
    rw [add_div] at h
    exact h.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc))

theorem test_step {x ℓ s t B : ℝ} (hx : 0 < x) (hℓ : 3 < ℓ)
    (hs : 0 < s) (ht : s ≤ t)
    (h₁ : B ≤ 2*(population ℓ t - population ℓ s))
    (h₂ : B ≤ population ℓ t - population ℓ s + 4)
    (hf : √x * ((rowAt x t).p:ℝ) * t < B*ℓ) :
    √x/ℓ ≤ potential (slope x ℓ) (t/x^2) - potential (slope x ℓ) (s/x^2) +
      corners x := by
  have hp : 0 < ((rowAt x t).p:ℝ) := price_pos _
  have ht' := hs.trans_le ht
  have hℓ' : 0 < ℓ := by linarith
  have he : √x/ℓ < B / (((rowAt x t).p:ℝ) * t) := by
    rw [div_lt_div_iff₀ hℓ' (by positivity), ← mul_assoc]
    exact hf
  have hq : 0 ≤ slope x ℓ := by unfold slope; positivity
  exact (he.le.trans (incidence_charge hx ht' h₁ h₂)).trans
    (add_le_add ((mul_le_mul_of_nonneg_left (base_step hx hℓ hs ht)
      (weight_nonneg _)).trans (potential_step hq (by positivity)
      (div_le_div_of_nonneg_right ht (by positivity)))) le_rfl)

theorem corner_budget {x ℓ j : ℝ} (hx : 1 ≤ x) (hℓ : ℓ ≤ 1321*x)
    (hj : j ≤ (686/10)*ℓ) :
    j*corners x < (31/1000)*√x := by
  have hx' : 0 < x := by linarith
  unfold corners
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hb : x ≤ √x*x^2 :=
    (show x ≤ x^2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_sqrt.mpr hx))
  linarith only [hb,hx',hℓ,hj]

end
end Paper.ShellJoint.Stopping
