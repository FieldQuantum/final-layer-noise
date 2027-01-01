import Paper.CycleCircuitLocalGeometry

/-!
# A uniform asymptotic rate for the unrestricted local pattern lemma

All constants here refer to the qualitative sufficiently-large-depth
argument of S3. They do not enter the separate numerical threshold in S11.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Local
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

variable {L d r : ℕ}

/-- A sufficient threshold, left in symbolic form. -/
def threshold : ℕ := max 16 ⌈exp 1000000⌉₊

theorem log_lower : 1/5 ≤ log (5/4) := by
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/5)
  rw [show (4:ℝ)/5 = (5/4)⁻¹ by norm_num,log_inv] at he
  linarith

theorem log_upper : log (4/3) ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]

theorem depth_large (h : threshold ≤ d) : 16 ≤ d := le_trans (le_max_left _ _) h

theorem log_large (h : threshold ≤ d) : 1000000 ≤ log (d:ℝ) := by
  have h₀ : ⌈exp 1000000⌉₊ ≤ d := le_trans (le_max_right _ _) h
  have h₁ : exp 1000000 ≤ (d:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h₀)
  simpa only [log_exp] using log_le_log (exp_pos _) h₁

theorem alpha_lower (h : threshold ≤ d) : 1 / (480 * log (d:ℝ)) ≤ forwardAlpha d := by
  have hlog : 0 < log (d:ℝ) := by linarith [log_large h]
  unfold forwardAlpha
  have h' : 1 / (480 * log (d:ℝ)) = (1/5)/(96 * log (d:ℝ)) := by ring
  rw [h']
  exact div_le_div_of_nonneg_right log_lower (by positivity)

theorem alpha_positive (h : threshold ≤ d) : 0 < forwardAlpha d :=
  lt_of_lt_of_le (by have : 0 < log (d:ℝ) := by linarith [log_large h]
                     positivity) (alpha_lower h)

theorem regime (h : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) : Regime L d := by
  have hlog : 0 < log (d:ℝ) := by linarith [log_large h]
  refine ⟨depth_large h, hN, alpha_positive h, ?_, ?_⟩
  · unfold forwardAlpha
    rw [div_le_iff₀ (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4),log_large h]
  · unfold forwardAlpha forwardT
    field_simp
    ring

theorem groups_lower (h : threshold ≤ d) : (d:ℝ) ≤ 16 * ((d/8:ℕ):ℝ) := by
  have hd := depth_large h
  exact_mod_cast (by omega : d ≤ 16 * (d/8))

theorem decay (h : threshold ≤ d) :
    exp (-(forwardAlpha d) * ((d/8:ℕ):ℝ)) * (d:ℝ)^3 ≤ 1 := by
  have hd := depth_large h
  have hpos : 0 < (d:ℝ) := by positivity
  have hlog := log_large h
  have hl : 0 < log (d:ℝ) := by linarith
  have hc : log (d:ℝ)^3 ≤ 27 * (d:ℝ) := by
    have h₀ : log (d:ℝ)/3 ≤ exp (log (d:ℝ)/3) := by
      linarith [add_one_le_exp (log (d:ℝ)/3)]
    have h₁ := pow_le_pow_left₀ (by positivity) h₀ 3
    rw [← exp_nat_mul,show (3:ℕ) * (log (d:ℝ)/3) = log (d:ℝ) by push_cast; ring,
      exp_log hpos] at h₁
    linarith
  have ha : 3*log (d:ℝ) ≤ forwardAlpha d * ((d/8:ℕ):ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (alpha_lower h) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg (log (d:ℝ))),groups_lower h]
  have he : (d:ℝ)^3 = exp (3 * log (d:ℝ)) := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hpos]
  rw [he,← exp_add,exp_le_one_iff]
  linarith

theorem geometry_scale (h : threshold ≤ d) :
    (120 * d * K_of_d d:ℝ)^2 ≤ 28800 * (d:ℝ)^3 := by
  have hd := depth_large h
  have hk : (K_of_d d:ℝ)^2 ≤ 2 * d := by exact_mod_cast K_of_d_sq_le_two_d (by omega : 2 ≤ d)
  linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (d:ℝ))]

theorem first_remainder (h : threshold ≤ d) :
    exp (-(forwardAlpha d) * ((d/8:ℕ):ℝ)) * ((120 * d * K_of_d d:ℝ)^2 * log (4/3))
      ≤ 28800 := by
  have h₁ := mul_le_mul_of_nonneg_left log_upper (sq_nonneg (120 * d * K_of_d d:ℝ))
  rw [mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (geometry_scale h))
    (exp_pos (-(forwardAlpha d) * ((d/8:ℕ):ℝ))).le
  exact h₂.trans (by linarith [decay h])

theorem second_remainder (h : threshold ≤ d) :
    2 * ((120 * d * K_of_d d:ℝ)^2) * exp (-(forwardT d)) ≤ 57600 := by
  have hd := depth_large h
  have hp : 0 < (d:ℝ) := by positivity
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have he : exp (-(forwardT d)) = ((d:ℝ)^12)⁻¹ := by
    unfold forwardT
    rw [exp_neg,show (12:ℝ) = (↑(12:ℕ):ℝ) by norm_num, exp_nat_mul,exp_log hp]
  rw [he, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [geometry_scale h, pow_le_pow_right₀ h₁ (by decide : 3 ≤ 12)]


theorem rounds (h : threshold ≤ d) (b : ℕ) :
    forwardRoundB b d / forwardAlpha d ≤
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
  exact add_le_add h₁ (add_le_add le_rfl (second_remainder h))

theorem overhead (h : threshold ≤ d) (b : ℕ) :
    (idleBound b d : ℝ) * log 2 + forwardCostBound b d ≤
      500000 * (1 + b * d * log d) := by
  have hbd : 0 ≤ (b:ℝ) * d := by positivity
  have hl : 1 ≤ log (d:ℝ) := by linarith [log_large h]
  have h₁ := mul_le_mul_of_nonneg_left hl hbd
  have h₂ := mul_le_mul_of_nonneg_left log_upper hbd
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hbd
  have h₄ := first_remainder h
  have h₅ := rounds h b
  unfold forwardCostBound idleBound
  push_cast
  linarith

theorem penalty (h : threshold ≤ d) (k : ℕ) :
    (1/11520:ℝ) * d * k ≤ swapPenalty (d/8) k := by
  unfold swapPenalty
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [groups_lower h, mul_le_mul_of_nonneg_right log_lower
    (by positivity : (0:ℝ) ≤ ((d/8:ℕ):ℝ))]

theorem exponent_le (h : threshold ≤ d) (k b : ℕ) :
    ((idleBound b d : ℝ) * log 2 + forwardCostBound b d - swapPenalty (d/8) k) / 2 ≤
      250000 * (1 + b * d * log d) - (1/23040:ℝ) * d * k := by
  linarith [overhead h b, penalty h k]

end
end Paper.CycleCircuit.Local
