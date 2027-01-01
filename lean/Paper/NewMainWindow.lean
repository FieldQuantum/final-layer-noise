import Paper.NewMethodsWindow
import Paper.SquareFarContrast

/-!
# Fixed-accuracy width for the printed arXiv rule

For fixed positive error, the cutoff eventually avoids the full-history
fallback. Dividing the width by the natural logarithm of the number of
sites gives a limit equal to the chosen multiplier, including rounding.
-/

set_option autoImplicit false
namespace Paper.NewMain
open Real Filter Topology Paper.NewMethods
noncomputable section

variable {K ε : ℝ}

private theorem sizes : Tendsto (fun L : ℕ => (↑(L*L) : ℝ)) atTop atTop := by
  simp only [← sq]
  exact tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))

private theorem split_log {n ε : ℝ} (hn : 0 < n) (he : 0 < ε) :
    log (2*n/ε) = log n + log (2/ε) := by
  rw [mul_comm (2 : ℝ), mul_div_assoc, log_mul hn.ne' (by positivity)]

/-- At fixed error the printed choice eventually uses a proper window. -/
theorem eventual_window (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ L : ℕ in atTop,
      let w := printed L K ε
      w = ⌈K * log (2 * ↑(L*L) / ε)⌉₊ ∧ 1 ≤ w ∧ w ≤ L / 4 := by
  filter_upwards [sizes.eventually (eventually_ge_atTop (2/ε)),
    SquareFar.logWindow_short (show 0 ≤ 2*K by positivity)] with L hn hw
  intro w
  have h2 : 1 < 2/ε := (lt_div_iff₀ he).mpr (by linarith)
  have hp := zero_lt_one.trans (h2.trans_le hn)
  have hb : ⌈K * log (2 * ↑(L*L) / ε)⌉₊ ≤ L / 4 := by
    apply le_trans _ hw
    apply Nat.ceil_mono
    rw [split_log hp he]
    linarith [mul_le_mul_of_nonneg_left (log_le_log (by positivity) hn) hK.le]
  have h : w = ⌈K * log (2 * ↑(L*L) / ε)⌉₊ := if_pos hb
  refine ⟨h,?_,h.le.trans hb⟩
  rw [h,split_log hp he]
  exact Nat.ceil_pos.mpr (mul_pos hK (add_pos (log_pos (h2.trans_le hn)) (log_pos h2)))

/-- The coefficient is independent of the fixed tolerance. -/
theorem width_limit (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1) :
    Tendsto (fun L : ℕ => (printed L K ε : ℝ) / log (↑(L*L) : ℝ)) atTop (𝓝 K) := by
  have hl : Tendsto (fun L : ℕ => log (↑(L*L) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp sizes
  have tail : Tendsto (fun L : ℕ =>
      (K * log (2/ε) + 1) / log (↑(L*L) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have upper : Tendsto (fun L : ℕ =>
      K + (K * log (2/ε) + 1) / log (↑(L*L) : ℝ)) atTop (𝓝 K) := by
    simpa only [add_zero] using tail.const_add K
  have h₂ : 0 < log (2/ε) := log_pos ((lt_div_iff₀ he).mpr (by linarith))
  have hls := sizes.eventually (eventually_gt_atTop 1)
  have limits := eventual_window hK he he'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [hls, limits] with L hn hw
    apply (le_div_iff₀ (log_pos hn)).mpr
    rw [hw.1, split_log (zero_lt_one.trans hn) he]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂.le) hK.le).trans (Nat.le_ceil _)
  · filter_upwards [hls, limits] with L hn hw
    rw [div_le_iff₀ (log_pos hn), add_mul, div_mul_cancel₀ _ (log_pos hn).ne',
      hw.1, split_log (zero_lt_one.trans hn) he, mul_add, ← add_assoc]
    exact (Nat.ceil_lt_add_one (add_nonneg (mul_pos hK (log_pos hn)).le (mul_pos hK h₂).le)).le

end
end Paper.NewMain
