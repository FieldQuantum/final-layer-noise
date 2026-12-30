import Paper.ReviewSlideIterate

/-!
# Decay of the midpoint area term and the finite-width correction
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

open Filter Topology
open Paper.CycleCircuit.Local (alpha_lower alpha_positive groups_lower log_upper)
variable {L d K : ℕ}

theorem alpha_strict (hd : threshold ≤ d) : 2*forwardAlpha d < 1 := by
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  unfold forwardAlpha
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4),log_large hd]

theorem alpha_inverse (hd : threshold ≤ d) :
    (2*forwardAlpha d)⁻¹ ≤ 240 * log (d:ℝ) := by
  have hp := alpha_positive hd
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  rw [←one_div,div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ (by positivity)).mp (alpha_lower hd)]

theorem log_cube (hd : threshold ≤ d) : log (d:ℝ)^3 ≤ 27 * (d:ℝ) := by
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  have hn := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have h₀ : log (d:ℝ)/3 ≤ exp (log (d:ℝ)/3) := by
    linarith [add_one_le_exp (log (d:ℝ)/3)]
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 3
  rw [← exp_nat_mul,show (3:ℕ) * (log (d:ℝ)/3) = log (d:ℝ) by push_cast; ring,
    exp_log hp] at h₁
  linarith

theorem depth_limit :
    Tendsto (fun d : ℕ => (d:ℝ)/log (d:ℝ)^2) atTop atTop := by
  have ht : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [eventually_ge_atTop threshold,ht.eventually (eventually_ge_atTop (27*C))]
    with d hd hc
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  rw [le_div_iff₀ (by positivity)]
  linarith [log_cube hd,mul_le_mul_of_nonneg_right hc (sq_nonneg (log (d:ℝ)))]

def areaExponent (d : ℕ) : ℝ := (d:ℝ)/(3840*log (d:ℝ))

theorem exponent_ge (hd : threshold ≤ d) :
    areaExponent d ≤ 2*forwardAlpha d * (((d-d/2)/4:ℕ):ℝ) := by
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  have hr : (d:ℝ) ≤ 16 * (((d-d/2)/4:ℕ):ℝ) := by
    have := depth_large hd
    exact_mod_cast (show d ≤ 16*((d-d/2)/4) by omega)
  have hp : 0 < 2*forwardAlpha d := mul_pos (by norm_num) (alpha_positive hd)
  rw [mul_comm, ← div_le_iff₀ hp,div_eq_mul_inv]
  refine le_trans (mul_le_mul_of_nonneg_left (alpha_inverse hd)
    (by unfold areaExponent; positivity)) ?_
  have he : areaExponent d * (240*log (d:ℝ)) = (d:ℝ)/16 := by
    unfold areaExponent
    field_simp
    ring
  linarith

theorem exponent_decay (hd : threshold ≤ d) :
    4*log (d:ℝ) ≤ areaExponent d := by
  have hl : 0 < log (d:ℝ) := by linarith [log_large hd]
  rw [areaExponent,le_div_iff₀ (by positivity)]
  linarith [log_cube hd,mul_le_mul_of_nonneg_right (log_large hd) (sq_nonneg (log (d:ℝ)))]

theorem area_log_limit :
    Tendsto (fun d : ℕ => log ((d:ℝ)^(5/2:ℝ)*exp (-(areaExponent d)))) atTop atBot := by
  have ht : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atBot.mpr fun C => ?_
  filter_upwards [eventually_ge_atTop threshold,ht.eventually (eventually_ge_atTop (-C))]
    with d hd hc
  have h := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  rw [log_mul (by positivity) (by positivity),log_rpow hp,log_exp]
  linarith [exponent_decay hd,log_large hd]

theorem area_small (hd : threshold ≤ d) :
    (d:ℝ)^3 * exp (-(areaExponent d)) ≤ 1 := by
  have h := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have he : (d:ℝ)^3 = exp (3*log (d:ℝ)) := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hp]
  rw [he,←exp_add,exp_le_one_iff]
  linarith [exponent_decay hd,log_large hd]

theorem correction_small (hd : threshold ≤ d) {n : ℕ} (hn : n ≤ (120*d*K)^2)
    (hs : 9*K^2 ≤ d) :
    (2*n:ℝ)*log (1+((d:ℝ)^12)⁻¹) ≤ 57600/(d:ℝ) := by
  have h := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h₂ : (n:ℝ) ≤ (120*d*K:ℝ)^2 := by exact_mod_cast hn
  have h₃ := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+((d:ℝ)^12)⁻¹)
  rw [add_sub_cancel_left] at h₃
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 2*n)).trans ?_
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) hp]
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans (geometry_scale hd hs)) hp.le
  linarith [pow_le_pow_right₀ h₁ (by decide : 4 ≤ 12)]

theorem correction_limit {n K : ℕ → ℕ}
    (hn : ∀ᶠ d in atTop, n d ≤ (120*d*K d)^2)
    (hs : ∀ᶠ d in atTop, 9*(K d)^2 ≤ d) :
    Tendsto (fun d => (2*n d:ℝ)*log (1+((d:ℝ)^12)⁻¹)) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => 57600/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 57600
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun d => mul_nonneg (by positivity)
      (log_nonneg (le_add_of_nonneg_right (by positivity)))
  filter_upwards [eventually_ge_atTop threshold,hn,hs] with d hd hn' hs'
  exact correction_small hd hn' hs'

end
end Paper.ReviewSlide
