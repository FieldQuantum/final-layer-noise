import Paper.CycleCircuitExposedRecords

/-!
# Decay after summing over all stopping records

The same symbolic threshold as for unrestricted rectangle suppression
suffices. A sixth-power bound on the logarithm absorbs the two factors of
logarithmic growth in the stopping test.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


theorem log_bound (hd : threshold ≤ d) : log (d:ℝ) ≤ 4 * log (K_of_d d:ℝ) := by
  have h₀ : 0 < d := lt_of_lt_of_le (by decide) (depth_large hd)
  have h : (d:ℝ) ≤ (K_of_d d:ℝ)^4 := by exact_mod_cast K_of_d_pow_ge d
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) h

theorem log_cell (hd : threshold ≤ d) : 250000 ≤ log (K_of_d d:ℝ) := by
  linarith [log_large hd,log_bound hd]

theorem cell_large (hd : threshold ≤ d) : 250000 ≤ K_of_d d := by
  have h : 0 < K_of_d d := K_of_d_pos (le_trans (by decide) (depth_large hd))
  have hk := log_le_sub_one_of_pos (by positivity : (0:ℝ) < K_of_d d)
  exact_mod_cast (by linarith [log_cell hd] : (250000:ℝ) ≤ K_of_d d)

theorem cell_eight (hd : threshold ≤ d) : 8 ≤ K_of_d d :=
  le_trans (by decide) (cell_large hd)

theorem records_scale (hd : threshold ≤ d) : 100000000 * (K_of_d d)^2 ≤ d := by
  have h := cell_large hd
  have h₁ : 10000 * K_of_d d ≤ (K_of_d d - 1)^2 := by
    have h₂ : 20000 ≤ K_of_d d - 1 := by omega
    have h₃ := Nat.mul_le_mul_right (K_of_d d - 1) h₂
    rw [sq]
    omega
  have h₄ := Nat.pow_le_pow_left h₁ 2
  rw [mul_pow, ← pow_mul] at h₄
  exact h₄.trans (K_of_d_pred_lt (le_trans (by decide) (depth_large hd))).le

theorem large (hd : threshold ≤ d) : (1000000000000:ℝ) ≤ d := by
  have h := Nat.mul_le_mul_left 100000000 (Nat.pow_le_pow_left (cell_large hd) 2)
  exact_mod_cast (le_trans (by decide : 1000000000000 ≤ 100000000*250000^2)
    (le_trans h (records_scale hd)))

theorem log_six {x : ℝ} (hx : 0 < x) (hl : 0 ≤ log x) : log x ^ 6 ≤ 46656 * x := by
  have h : log x / 6 ≤ exp (log x / 6) := by linarith [add_one_le_exp (log x / 6)]
  have h₁ := pow_le_pow_left₀ (by positivity) h 6
  rw [← exp_nat_mul,show (6:ℕ) * (log x/6) = log x by push_cast; ring,exp_log hx] at h₁
  linarith

theorem tolerance_mul (hd : threshold ≤ d) :
    tolerance (K_of_d d) * log (d:ℝ) ≤ 1 / 100000000000 := by
  let K := K_of_d d
  have h : 250000 ≤ K := cell_large hd
  have hl : 250000 ≤ log (K:ℝ) := log_cell hd
  have h₀ : 0 < (K:ℝ) := by positivity
  have h₁ : 0 < ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K/8)
  have h₂ : (K:ℝ) ≤ 16 * ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : K ≤ 16 * (K/8))
  have h₃ : log (3*(K:ℝ)^2) ≤ 3 * log (K:ℝ) := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₄ : 0 ≤ log (K:ℝ) := by linarith
  have h₅ : log (d:ℝ) ≤ 4 * log (K:ℝ) := log_bound hd
  have h₆ := mul_le_mul h₃ h₅ (by linarith [log_large hd]) (by positivity)
  have h₇ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 250000) hl 4) (sq_nonneg (log (K:ℝ)))
  change log (3*(K:ℝ)^2) / ((K/8:ℕ):ℝ) * log (d:ℝ) ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ h₁]
  linarith only [h₆,h₇,h₂,log_six h₀ h₄,h₁]

theorem tolerance_le (hd : threshold ≤ d) : tolerance (K_of_d d) ≤ 1/2 := by
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_right h.le (show 0 ≤ log (d:ℝ) by linarith [log_large hd])
  linarith [log_large hd,tolerance_mul hd]

theorem boundary_le (hd : threshold ≤ d) {k b : ℕ} (hk : 1 ≤ k)
    (hr : (b:ℝ) / k ≤ tolerance (K_of_d d)) : 2*b ≤ k := by
  have h := (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp (hr.trans (tolerance_le hd))
  exact_mod_cast (by linarith : 2*(b:ℝ) ≤ k)

theorem local_exponent (hd : threshold ≤ d) {k b : ℕ} (hk : 1 ≤ k)
    (hr : (b:ℝ) / k ≤ tolerance (K_of_d d)) :
    250000 * (1 + b * d * log (d:ℝ)) - (1/23040:ℝ) * d * k ≤ -(d:ℝ)/50000 := by
  have hl : 0 ≤ log (d:ℝ) := by linarith [log_large hd]
  have h := (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp hr
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ (d:ℝ) * log d by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (tolerance_mul hd) (show 0 ≤ (d:ℝ)*k by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (1:ℝ) ≤ k)
    (show 0 ≤ (d:ℝ) by positivity)
  linarith only [h₁,h₂,h₃,large hd]

theorem count_exp (hd : threshold ≤ d) :
    (((K_of_d d/8)*2^(3*K_of_d d^2):ℕ):ℝ) ≤ exp ((d:ℝ)/100000) := by
  let K := K_of_d d
  have hk : 1 ≤ K := le_trans (by decide) (cell_large hd)
  have h₁ : ((K/8:ℕ):ℝ) ≤ exp ((K:ℝ)^2) := by
    have h : K/8 ≤ K^2 := (Nat.div_le_self K 8).trans (Nat.le_self_pow (by decide) _)
    linarith [add_one_le_exp ((K:ℝ)^2),show ((K/8:ℕ):ℝ) ≤ (K:ℝ)^2 by exact_mod_cast h]
  have h₂ : (2:ℝ)^(3*K^2) ≤ exp 1 ^ (3*K^2) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  have h₃ : 100000000 * (K:ℝ)^2 ≤ d := by exact_mod_cast records_scale hd
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [h₃,sq_nonneg (K:ℝ)]

theorem total_record_cost (hd : threshold ≤ d) (hv : v ∈ grid N) (hs : side v u) :
    ((records N (K_of_d d) v u).card:ℝ) * exp (-(d:ℝ)/50000) ≤ exp (-(d:ℝ)/100000) := by
  have hk : 0 < K_of_d d := lt_of_lt_of_le (by decide) (cell_large hd)
  have hc : ((records N (K_of_d d) v u).card:ℝ) ≤ exp ((d:ℝ)/100000) :=
    le_trans (by exact_mod_cast records_card hk hv hs) (count_exp hd)
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

end
end Paper.CycleCircuit.Exposed
