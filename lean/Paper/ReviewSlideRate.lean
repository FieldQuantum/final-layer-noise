import Paper.ReviewSlideGeometry

/-!
# Uniform cost bound for variable cell counts satisfying the area constraint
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

open Paper.CycleCircuit.Local (log_lower log_upper groups_lower decay alpha_positive alpha_lower)
variable {L d K : ℕ}

theorem regime (h : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ count L d K) : Regime L d K := by
  have hlog : 0 < log (d:ℝ) := by linarith [log_large h]
  refine ⟨depth_large h,hK,hs,?_, hN, alpha_positive h, ?_, ?_⟩
  · unfold forwardAlpha
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4),log_large h]
  · unfold forwardAlpha
    rw [div_le_iff₀ (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4),log_large h]
  · unfold forwardAlpha forwardT
    field_simp
    ring
theorem geometry_scale (h : threshold ≤ d) (hs : 9*K^2 ≤ d) :
    (120 * d * K:ℝ)^2 ≤ 28800 * (d:ℝ)^3 := by
  have hd := depth_large h
  have hk : (K:ℝ)^2 ≤ 2 * d := by exact_mod_cast (by omega : K^2 ≤ 2*d)
  linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (d:ℝ))]

theorem first_remainder (h : threshold ≤ d) (hs : 9*K^2 ≤ d) :
    exp (-(forwardAlpha d) * ((d/8:ℕ):ℝ)) * ((120 * d * K:ℝ)^2 * log (4/3))
      ≤ 28800 := by
  have h₁ := mul_le_mul_of_nonneg_left log_upper (sq_nonneg (120 * d * K:ℝ))
  rw [mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (geometry_scale h hs))
    (exp_pos (-(forwardAlpha d) * ((d/8:ℕ):ℝ))).le
  exact h₂.trans (by linarith [decay h])

theorem second_remainder (h : threshold ≤ d) (hs : 9*K^2 ≤ d) :
    2 * ((120 * d * K:ℝ)^2) * exp (-(forwardT d)) ≤ 57600 := by
  have hd := depth_large h
  have hp : 0 < (d:ℝ) := by positivity
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have he : exp (-(forwardT d)) = ((d:ℝ)^12)⁻¹ := by
    unfold forwardT
    rw [exp_neg,show (12:ℝ) = (↑(12:ℕ):ℝ) by norm_num, exp_nat_mul,exp_log hp]
  rw [he, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [geometry_scale h hs, pow_le_pow_right₀ h₁ (by decide : 3 ≤ 12)]


theorem rounds (h : threshold ≤ d) (hs : 9*K^2 ≤ d) (b : ℕ) :
    forwardRoundB b d K / forwardAlpha d ≤
      368640 * b * d * log d + (1 + 192 * b * d + 57600) := by
  have hp := alpha_positive h
  have hl : 0 < log (d:ℝ) := by linarith [log_large h]
  have hinv : (forwardAlpha d)⁻¹ ≤ 480 * log (d:ℝ) := by
    rw [← one_div,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (alpha_lower h)
  have hb : 0 ≤ 768 * (b:ℝ) * d := by positivity
  have h₁ : 768 * (b:ℝ) * d * log (4/3) / forwardAlpha d ≤
      368640 * b * d * log d := by
    rw [div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left log_upper hb)
      (inv_nonneg.mpr hp.le)).trans
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left hinv hb).trans_eq (by ring)
  unfold forwardRoundB
  rw [add_div,mul_div_cancel_left₀ _ hp.ne']
  exact add_le_add h₁ (add_le_add le_rfl (second_remainder h hs))

theorem overhead (h : threshold ≤ d) (hs : 9*K^2 ≤ d) (b : ℕ) :
    (idleBound b d : ℝ) * log 2 + forwardCostBound b d K ≤
      500000 * (1 + b * d * log d) := by
  have hbd : 0 ≤ (b:ℝ) * d := by positivity
  have hl : 1 ≤ log (d:ℝ) := by linarith [log_large h]
  have h₁ := mul_le_mul_of_nonneg_left hl hbd
  have h₂ := mul_le_mul_of_nonneg_left log_upper hbd
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hbd
  have h₄ := first_remainder h hs
  have h₅ := rounds h hs b
  unfold forwardCostBound idleBound
  push_cast
  linarith

theorem penalty_lower (h : threshold ≤ d) (k : ℕ) :
    (1/11520:ℝ) * d * k ≤ penalty (d/8) k := by
  unfold penalty
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [groups_lower h, mul_le_mul_of_nonneg_right log_lower
    (by positivity : (0:ℝ) ≤ ((d/8:ℕ):ℝ))]

theorem exponent_le (h : threshold ≤ d) (hs : 9*K^2 ≤ d) (k b : ℕ) :
    ((idleBound b d : ℝ) * log 2 + forwardCostBound b d K - penalty (d/8) k) / 2 ≤
      250000 * (1 + b * d * log d) - (1/23040:ℝ) * d * k := by
  linarith [overhead h hs b, penalty_lower h k]

end
end Paper.ReviewSlide
