import Paper.DepthGeometryIntegral

/-!
# The first scaled interval in arXiv S9

With only the printed lower bound ℓ - 3 ≥ 1317x, replacing the slope by
its reference value changes both the logarithmic and the linear widths of
the first interval. The extra linear contribution fits in the allowance
12.54 log x. The estimate also applies at x = 1.
-/

set_option autoImplicit false

namespace Paper.NewContour

open Real Paper.ShellJoint.Stopping

noncomputable section

variable {x ℓ : ℝ}

theorem linear_log (hx : 1 ≤ x) : 1 - 1/x^2 ≤ 2*log x := by
  have hx' : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < 1/x^2 by positivity)
  rw [log_div (by norm_num) (by positivity), log_one, log_pow, Nat.cast_ofNat] at h
  linarith only [h]

/-- The doubled first band includes the extra term from the linear density. -/
theorem extra (hx : 1 ≤ x) :
    4*log x/(32/100) + 10000*(1-1/x^2)/((32/100)*1317^2) ≤ 1254/100*log x := by
  have h := linear_log hx
  norm_num at h ⊢
  linarith only [h, log_nonneg hx]

/-- The reference slope suffices even without the stronger lower bound 1320x on ℓ. -/
theorem slope_le (hx : 1 ≤ x) (hℓ : 1317*x ≤ ℓ-3) :
    slope x ℓ ≤ 1/(2*1317^2) := by
  have hp : 0 < ℓ-3 := by linarith
  have h := pow_le_pow_left₀ (by linarith) hℓ 2
  rw [Paper.ShellJoint.Stopping.slope, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

/-- At the reference slope the change of lower endpoint is exact. -/
theorem first_interval (hx : 1 ≤ x) :
    potential (1/(2*1317^2)) 487872000 - potential (1/(2*1317^2)) (10000/x^2) =
      logarithmic + linear/(2*1317^2) +
        (4*log x/(32/100) + 10000*(1-1/x^2)/((32/100)*1317^2)) := by
  have hx' : 0 < x := by linarith
  have hz : 10000/x^2 ≤ 10000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ hx (n := 2)]
  rw [endpoint_value _ hz]
  unfold base
  rw [log_div (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  ring

/-- Bound the primitive itself by comparison with the constant reference slope. -/
theorem primitive (hx : 1 ≤ x) (hℓ : 1317*x ≤ ℓ-3) :
    potential (slope x ℓ) 487872000 - potential (slope x ℓ) (10000/x^2) <
      48252/1000 + 1254/100*log x := by
  have hx' : 0 < x := by linarith
  have hz : 10000/x^2 ≤ 10000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ hx (n := 2)]
  have hcomp : potential (slope x ℓ) 487872000 - potential (slope x ℓ) (10000/x^2) ≤
      potential (1/(2*1317^2)) 487872000 - potential (1/(2*1317^2)) (10000/x^2) := by
    rw [endpoint_value _ hz, endpoint_value _ hz]
    have hs := slope_le hx hℓ
    have hl := mul_le_mul_of_nonneg_right hs (show 0 ≤ linear by linarith only [linear_lower])
    have he := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hz)
    unfold base
    linarith only [hl, he]
  rw [first_interval hx] at hcomp
  exact hcomp.trans_lt (add_lt_add_of_lt_of_le interval_budget (extra hx))

/-- Compare two scales by applying log t ≤ t - 1 to the ratio of their square roots. -/
theorem decreasing :
    StrictAntiOn (fun x : ℝ => (48252/1000 + 1254/100*log x)/√x) (Set.Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans hxy
  have h₁ : 0 < √x := sqrt_pos_of_pos hx'
  have h₂ : 0 < √y := sqrt_pos_of_pos hy'
  have hd := sqrt_lt_sqrt hx'.le hxy
  have h := log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [log_div h₂.ne' h₁.ne', log_sqrt hy'.le, log_sqrt hx'.le] at h
  have hh := mul_le_mul_of_nonneg_right h h₁.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h₁.ne'] at hh
  rw [div_lt_div_iff₀ h₂ h₁]
  linarith only [hh, hd, mul_le_mul_of_nonneg_right hd.le (log_nonneg hx)]

theorem normalized (hx : 1 ≤ x) :
    (48252/1000 + 1254/100*log x)/√x ≤ 48252/1000 := by
  have h := decreasing.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa only [log_one, mul_zero, add_zero, sqrt_one, div_one] using h

/-- The scaled integral in the stopping test, with the coefficient used in arXiv S9. -/
theorem integral (hx : 1 ≤ x) (hℓ : 1317*x ≤ ℓ-3) :
    (∫ u in (10000/x^2)..(487872000), weight u * (1/u + slope x ℓ)) / √x <
      (48252/1000 + 1254/100*log x)/√x ∧
    (48252/1000 + 1254/100*log x)/√x ≤ 48252/1000 := by
  have hx' : 0 < x := by linarith
  have hu : 10000/x^2 ≤ 487872000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ hx (n := 2)]
  rw [DepthGeometry.stopping_integral _ (by positivity) hu, div_lt_div_iff_of_pos_right (by positivity)]
  exact ⟨primitive hx hℓ, normalized hx⟩


/-- The three charges in the printed stopping budget are strictly below 64.97 widths. -/
theorem total {J : ℝ} (hx : 1 ≤ x) (hl : 1317*x ≤ ℓ-3)
    (hu : ℓ ≤ 1321*x) (hj : J ≤ (686/10)*ℓ) :
    (2*6000 + 6 + 10000 + 10^8/(4*(ℓ-3)^2))/ℓ +
    (∫ u in (10000/x^2)..(487872000), weight u * (1/u + slope x ℓ))/√x +
    J*corners x/√x < 6497/100 := by
  have hs := initial_budget (show 1320 ≤ ℓ by linarith)
  have hi := (integral hx hl).1.trans_le (integral hx hl).2
  have hc := (div_lt_iff₀ (sqrt_pos_of_pos (show 0 < x by linarith))).mpr
    (corner_budget hx hu hj)
  linarith only [hs, hi, hc]

end

end Paper.NewContour
