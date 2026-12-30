import Paper.ReviewWholeSize
import Paper.ReviewSlideRate
import Paper.ReviewSlideMarked

/-!
# SM S3, uniform asymptotic estimates

The tolerance is controlled by the logarithm squared divided by the cell count.
A common depth threshold suffices for every cell count in the area regime.
-/
set_option autoImplicit false

namespace Paper.ReviewWhole
open Finset Real FinalLayer Filter Topology
open Paper.CoarseGrid
open Paper.ReviewSlide (MarkedCycle updates marked_charges)
open Paper.CycleCircuit.Local (threshold depth_large log_large alpha_lower groups_lower)
open Paper.CycleCircuit.Exposed (tolerance log_bound cell_large log_cell records_scale)
noncomputable section

variable {d K V : ℕ}

theorem quarter_width (hd : threshold ≤ d) :
    (K_of_d d : ℝ)^2 ≤ 4 * √(d:ℝ) := by
  have hk := cell_large hd
  have h₁ : K_of_d d ≤ 2 * (K_of_d d - 1) := by omega
  have h₂ := Nat.pow_le_pow_left h₁ 4
  rw [mul_pow] at h₂
  have h₃ : (K_of_d d)^4 ≤ 2^4 * d :=
    h₂.trans (Nat.mul_le_mul_left _ (K_of_d_pred_lt
      (le_trans (by decide) (depth_large hd))).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
  norm_num
  exact_mod_cast h₃

theorem tolerance_quarter (hd : threshold ≤ d) :
    tolerance (K_of_d d) * log (d:ℝ) ≤ 16 * (log (d:ℝ))^2 / (K_of_d d:ℝ) := by
  let k := K_of_d d
  have hk : 250000 ≤ k := cell_large hd
  have hl : 0 ≤ log (d:ℝ) := by linarith [log_large hd]
  have hr : 0 < ((k/8:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k/8)
  have he : (k:ℝ) ≤ 16 * ((k/8:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ 16 * (k/8))
  have hsmall : 100000000*(k:ℝ)^2 ≤ d := by exact_mod_cast records_scale hd
  have h₁ : log (3*(k:ℝ)^2) ≤ log (d:ℝ) :=
    log_le_log (by positivity) (by linarith [sq_nonneg (k:ℝ)])
  have h₂ := mul_le_mul_of_nonneg_right h₁ hl
  change log (3*(k:ℝ)^2) / ((k/8:ℕ):ℝ) * log (d:ℝ) ≤ 16 * (log (d:ℝ))^2 / (k:ℝ)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hr (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (k:ℝ) by positivity),
    mul_le_mul_of_nonneg_right he (sq_nonneg (log (d:ℝ)))]

theorem quarter_tendsto : Tendsto (fun d => (K_of_d d:ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (show Tendsto K_of_d atTop atTop from ?_)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a^4)] with n hn
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _) (hn.trans (K_of_d_pow_ge n))

theorem tolerance_vanishes :
    Tendsto (fun d => tolerance (K_of_d d) * log (d:ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun d => 256 * ((log (K_of_d d:ℝ))^2 / (K_of_d d:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp quarter_tendsto).const_mul 256
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop threshold] with d hd
    have hp : 1 ≤ (K_of_d d:ℝ) := by exact_mod_cast (by have := cell_large hd; omega : 1 ≤ K_of_d d)
    have h₁ := log_nonneg (show 1 ≤ 3*(K_of_d d:ℝ)^2 by nlinarith)
    have h₂ : 0 ≤ log (d:ℝ) := by linarith [log_large hd]
    unfold tolerance
    exact mul_nonneg (div_nonneg h₁ (by positivity)) h₂
  · filter_upwards [eventually_ge_atTop threshold] with d hd
    refine (tolerance_quarter hd).trans ?_
    rw [← mul_div_assoc]
    have h₁ := pow_le_pow_left₀ (show 0 ≤ log (d:ℝ) by linarith [log_large hd]) (log_bound hd) 2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem unequal_updates {k : ℕ} (hk : k ≤ d) (path : Fin (d/8) → MarkedCycle d k) :
    d/8 * k ≤ 32 * ∑ j, updates (path j) := by
  have hs := sum_le_sum (s := univ) (fun j _ => marked_charges hk (path j))
  rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at hs

theorem exponential_decay (hd : threshold ≤ d) {α : ℝ} (hα : forwardAlpha d ≤ α) :
    exp (-α * (((d - d/2)/4:ℕ):ℝ)) ≤ ((d:ℝ)^4)⁻¹ := by
  have h0 := depth_large hd
  have hpos : 0 < (d:ℝ) := by positivity
  have hlog := log_large hd
  have hl : 0 < log (d:ℝ) := by linarith
  have hc : log (d:ℝ)^3 ≤ 27 * (d:ℝ) := by
    have h₀ : log (d:ℝ)/3 ≤ exp (log (d:ℝ)/3) := by
      linarith [add_one_le_exp (log (d:ℝ)/3)]
    have h₁ := pow_le_pow_left₀ (by positivity) h₀ 3
    rw [← exp_nat_mul,show (3:ℕ) * (log (d:ℝ)/3) = log (d:ℝ) by push_cast; ring,
      exp_log hpos] at h₁
    linarith
  have ha : 4*log (d:ℝ) ≤ α * (((d - d/2)/4:ℕ):ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((alpha_lower hd).trans hα) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hg : ((d/8:ℕ):ℝ) ≤ (((d-d/2)/4:ℕ):ℝ) := by exact_mod_cast (by omega : d/8 ≤ (d-d/2)/4)
    linarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg (log (d:ℝ))),groups_lower hd]
  have he : (d:ℝ)^4 = exp (4 * log (d:ℝ)) := by
    rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hpos]
  rw [he,← exp_neg,exp_le_exp]
  linarith

theorem remainders (hd : threshold ≤ d) (hK : 9*K^2 ≤ d) (hv : V ≤ (120*d*K)^2) :
    (V:ℝ) * ((d:ℝ)^12)⁻¹ ≤ 28800 / d ∧
      (V:ℝ) * exp (-(log (5/4) / 4 / (12 * log (d:ℝ))) * (((d - d/2)/4:ℕ):ℝ))
        ≤ 28800 / d := by
  have h0 := depth_large hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 0 < (d:ℝ) := by positivity
  have hv' : (V:ℝ) ≤ 28800 * (d:ℝ)^3 := (show (V:ℝ) ≤ (120 * d * K:ℝ)^2 by
    exact_mod_cast hv).trans (ReviewSlide.geometry_scale hd hK)
  have h4 : (V:ℝ) * ((d:ℝ)^4)⁻¹ ≤ 28800 / d := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hp]
    linarith [mul_le_mul_of_nonneg_right hv' hp.le]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h4,
      le_trans (mul_le_mul_of_nonneg_left (exponential_decay hd ?_) (by positivity)) h4⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd' (by decide : 4 ≤ 12)) |>
      (by simpa only [one_div] using ·)
  · have hlog : 0 < log (d:ℝ) := by linarith [log_large hd]
    unfold forwardAlpha
    rw [div_div]
    exact div_le_div_of_nonneg_left (log_nonneg (by norm_num)) (by positivity) (by linarith)

theorem uniform_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K V : ℕ, 9*K^2 ≤ d → V ≤ (120*d*K)^2 →
      (V:ℝ) * ((d:ℝ)^12)⁻¹ < ε ∧
      (V:ℝ) * exp (-(log (5/4) / 4 / (12 * log (d:ℝ))) * (((d - d/2)/4:ℕ):ℝ)) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (28800 / ε)
  refine ⟨max threshold n,fun d hd K V hK hv => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  have hp := depth_large ha
  have hlt : 28800 / (d:ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ hε]
    exact hn.trans_le (by exact_mod_cast hb)
  have h := remainders ha hK hv
  exact ⟨h.1.trans_lt hlt,h.2.trans_lt hlt⟩

end
end Paper.ReviewWhole
