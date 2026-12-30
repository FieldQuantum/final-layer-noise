import Paper.SquareFar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# S6, empty-mask cost and sublogarithmic losses

The loss exponent is explicit. With expected losses o(log n), it tends
to zero, so isolating the empty mask costs precisely n to a vanishing
power. This step applies to averages of nonnegative mask-specific errors.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset FinalLayer Filter Topology Asymptotics
noncomputable section

def emptyProbability (n : ℕ) (γ : ℝ) : ℝ := (1-γ)^n

theorem empty_weight (V : Type) [Fintype V] [DecidableEq V] (γ : ℝ) :
    maskWeight γ (∅ : Finset V) = emptyProbability (Fintype.card V) γ := by
  simp [maskWeight, emptyProbability]

theorem empty_mask_le {V : Type} [Fintype V] [DecidableEq V]
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (e : Finset V → ℝ) (he : ∀ S, 0 ≤ e S) :
    emptyProbability (Fintype.card V) γ * e ∅ ≤ ∑ S, maskWeight γ S * e S := by
  rw [← empty_weight V]
  exact single_le_sum (f := fun S => maskWeight γ S * e S)
    (fun S _ => mul_nonneg
      (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)) (he S))
    (mem_univ _)

theorem emptyProbability_pos (n : ℕ) {γ : ℝ} (h : γ < 1) :
    0 < emptyProbability n γ := pow_pos (sub_pos.mpr h) _

/-- At fixed expected replacement count, empty masks have positive limiting mass. -/
theorem empty_limit (K : ℝ) :
    Tendsto (fun n : ℕ => emptyProbability n (K/n)) atTop (𝓝 (Real.exp (-K))) := by
  have h := (tendsto_one_plus_div_rpow_exp (-K)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_natCast, neg_div, ← sub_eq_add_neg,
    emptyProbability] using h

theorem empty_log_bounds (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    0 ≤ -Real.log (emptyProbability n γ) ∧
      -Real.log (emptyProbability n γ) = -(n:ℝ) * Real.log (1-γ) ∧
      -Real.log (emptyProbability n γ) ≤ n * γ / (1-γ) := by
  have hp := sub_pos.mpr h1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, inv_eq_one_div, show 1/(1-γ) - 1 = γ/(1-γ) by field_simp] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  rw [← mul_div_assoc, mul_neg] at h'
  rw [emptyProbability, Real.log_pow]
  refine ⟨neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Real.log_nonpos hp.le (by linarith))), ?_, h'⟩
  ring

/-- Expected independent losses smaller than logarithmic. -/
def Sublog (γ : ℕ → ℝ) : Prop :=
  (fun n : ℕ => (n : ℝ) * γ n) =o[atTop] (fun n : ℕ => Real.log n)

theorem sublog_rate_zero {γ : ℕ → ℝ} (h : Sublog γ) : Tendsto γ atTop (𝓝 0) := by
  have ht := h.tendsto_div_nhds_zero.mul log_over_n
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  have hn0 : (0 : ℝ) < n := by linarith
  field_simp

theorem sublog_log_cost {γ : ℕ → ℝ} (h : Sublog γ) :
    (fun n : ℕ => n * γ n / (1 - γ n)) =o[atTop] (fun n : ℕ => Real.log n) := by
  have hne : ∀ᶠ n : ℕ in atTop, Real.log n = 0 → (n : ℝ) * γ n / (1 - γ n) = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    exact fun h0 => ((Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)).ne' h0).elim
  rw [isLittleO_iff_tendsto' hne]
  have hz := (sublog_rate_zero h).const_sub 1
  have ht := h.tendsto_div_nhds_zero.div hz (by norm_num)
  rw [zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_right_comm]

/-- The exponent quantifying the exact conditioning loss. -/
def costExponent (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (emptyProbability n (γ n)) / Real.log n

theorem costExponent_nonneg {γ : ℕ → ℝ} {n : ℕ} (h0 : 0 ≤ γ n) (h1 : γ n < 1) :
    0 ≤ costExponent γ n :=
  div_nonneg (empty_log_bounds n h0 h1).1 (Real.log_natCast_nonneg _)

theorem costExponent_limit {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) :
    Tendsto (costExponent γ) atTop (𝓝 0) := by
  have hu := (sublog_rate_zero h).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sublog_log_cost h).tendsto_div_nhds_zero ?_ ?_
  · filter_upwards [h0, hu] with n hl hn
    exact costExponent_nonneg hl hn
  · filter_upwards [h0, hu] with n hl hn
    exact div_le_div_of_nonneg_right (empty_log_bounds n hl hn).2.2 (Real.log_natCast_nonneg _)

theorem empty_log_littleO {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) :
    (fun n => -Real.log (emptyProbability n (γ n))) =o[atTop] (fun n : ℕ => Real.log n) := by
  apply (isLittleO_iff_tendsto' _).mpr (costExponent_limit h h0)
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  exact fun he => ((Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)).ne' he).elim

theorem empty_as_power {γ : ℕ → ℝ} {n : ℕ} (hn : 1 < n) (h1 : γ n < 1) :
    emptyProbability n (γ n) = (n : ℝ) ^ (-costExponent γ n) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  rw [costExponent, Real.rpow_def_of_pos (by linarith)]
  rw [neg_div, neg_neg, mul_div_cancel₀ _ hl.ne', Real.exp_log (emptyProbability_pos _ h1)]

/-- A direct formulation of Pr(empty) = n^(-o(1)). -/
theorem empty_subpolynomial {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ e n ∧ emptyProbability n (γ n) = (n : ℝ) ^ (-e n) := by
  refine ⟨costExponent γ, costExponent_limit h h0, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), h0,
    (sublog_rate_zero h).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n hn hl hu
  exact ⟨costExponent_nonneg hl hu, empty_as_power hn hu⟩

/-- A deterministic finite-size recovery bound. -/
theorem recover_full {γ : ℕ → ℝ} {n : ℕ} (hn : 1 < n) (h1 : γ n < 1)
    {full δ : ℝ} (h : emptyProbability n (γ n) * full ≤ δ) :
    full ≤ δ * (n : ℝ) ^ costExponent γ n := by
  have hp : 0 < (n : ℝ) := by positivity
  rw [empty_as_power hn h1, Real.rpow_neg hp.le, mul_comm, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp h

/-- The polynomial error exponent loses only a vanishing term. -/
theorem recover_polynomial {γ : ℕ → ℝ} {n : ℕ} (hn : 1 < n) (h1 : γ n < 1)
    {full δ a : ℝ} (h : emptyProbability n (γ n) * full ≤ δ)
    (hd : δ ≤ (n : ℝ) ^ (-a)) :
    full ≤ (n : ℝ) ^ (-a + costExponent γ n) := by
  have hp : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_add hp]
  exact (recover_full hn h1 h).trans (mul_le_mul_of_nonneg_right hd
    (Real.rpow_pos_of_pos hp _).le)

end
end Paper.SquareFar
