import Paper.ShellJointStopNumbers

/-!
# Uniform bound on the stopping primitive

The linear part of the first scaled interval has lower endpoint 10000/x².
We account for its extra length explicitly. The inequality
ℓ−3 ≥ 1320x−3 supplies enough slack in the total linear term.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real
noncomputable section

def slope (x ℓ : ℝ) : ℝ := x^2 / (2*(ℓ-3)^2)

theorem endpoint_value (q : ℝ) {z : ℝ} (hz : z ≤ 10000) :
    potential q 487872000 - potential q z =
      logarithmic + q*linear + (200/32)*(base q 10000 - base q z) := by
  simp only [potential,band1,band2,band3,band4,band5,band6,band7,band8,band9,band10,
    Profile.prepend,Profile.last]
  have hm (u : ℝ) (h : 10000 ≤ u) : min z u = z := min_eq_left (hz.trans h)
  have hn (u : ℝ) (h : u ≤ 487872000) : min 487872000 u = u := min_eq_right h
  simp (disch := norm_num) only [hm,hn]
  unfold logarithmic linear base
  ring

theorem linear_scaled {x ℓ : ℝ} (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ) :
    slope x ℓ*linear + 62500*slope x ℓ*(1 - 1/x^2) ≤ linear/(2*1317^2) := by
  have hx' : 0 < x := by linarith
  have hℓ' : 0 < ℓ - 3 := by linarith
  have hs : (1317*x)^2 + 3000*(x^2-1) ≤ (ℓ-3)^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1320*x-3 by linarith)
      (show 1320*x-3 ≤ ℓ-3 by linarith) 2
    nlinarith only [hh, sq_nonneg (x-1), hx]
  have hc := linear_lower
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ linear by linarith)
  have hw := mul_le_mul_of_nonneg_right hc (show 0 ≤ x^2-1 by nlinarith)
  have he : slope x ℓ*linear + 62500*slope x ℓ*(1 - 1/x^2) =
      (x^2*linear + 62500*(x^2-1))/(2*(ℓ-3)^2) := by
    unfold slope
    field_simp
    ring
  rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,hw,show 0 ≤ x^2-1 by nlinarith]

theorem endpoint_scaled {x ℓ : ℝ} (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ) :
    potential (slope x ℓ) 487872000 - potential (slope x ℓ) (10000/x^2) <
      48252/1000 + 4*log x/(32/100) := by
  have hx' : 0 < x := by linarith
  have hz : 10000 / x^2 ≤ 10000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [endpoint_value _ hz]
  unfold base
  rw [log_div (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  have he := linear_scaled hx hℓ
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [interval_budget,he]

theorem scaled_log {x : ℝ} (hx : 1 ≤ x) :
    48252/1000 + 4*log x/(32/100) ≤ 48252/1000*√x := by
  have h := log_le_sub_one_of_pos (sqrt_pos_of_pos (by linarith : 0 < x))
  rw [log_sqrt (by linarith)] at h
  linarith only [h, one_le_sqrt.mpr hx]

theorem potential_mono {q z y : ℝ} (hq : 0 ≤ q) (hz : 0 < z) (hy : z ≤ y) :
    potential q z ≤ potential q y := by
  apply sub_nonneg.mp
  exact (mul_nonneg (weight_nonneg y) (sub_nonneg.mpr (base_mono hq hz hy))).trans
    (potential_step hq hz hy)

theorem potential_budget {x ℓ z y : ℝ} (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ)
    (hz : 10000/x^2 ≤ z) (hy : y ≤ 487872000) (hy' : 0 < y) :
    potential (slope x ℓ) y - potential (slope x ℓ) z < 48252/1000*√x := by
  have hx' : 0 < x := by linarith
  have hq : 0 ≤ slope x ℓ := by unfold slope; positivity
  refine lt_of_le_of_lt
    (sub_le_sub (potential_mono hq hy' hy) (potential_mono hq (by positivity) hz))
    ((endpoint_scaled hx hℓ).trans_le (scaled_log hx))

end
end Paper.ShellJoint.Stopping
