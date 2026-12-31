import Paper.NewMainWindow

/-!
# Actual integer window at fixed precision

A fixed reciprocal word M need only be positive. Both the ordinary
ceiling reciprocal and the scanned binary input produce such words.
The width of the integer rule divided by log n tends to K / log 2.
-/
set_option autoImplicit false
namespace Paper.NewMain
open Real Filter Topology Paper.NewMethods
open Paper.OracleInput (scale rows)
noncomputable section

variable {L K M : ℕ}

private theorem scale_bounds (hn : 1 ≤ L) (hM : 1 ≤ M) (K : ℕ) :
    let n := (↑L : ℝ)
    let a := K / log 2
    let w := (↑(K * scale L M) : ℝ)
    a * log n ≤ w ∧ w ≤ a * log (2*n/(M:ℝ)⁻¹) := by
  intro n a w
  have h : 0 < log 2 := log_pos (by norm_num)
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hn' : 0 < (L : ℝ) := Nat.cast_pos.mpr hn
  have lo : log (L : ℝ) ≤ (scale L M : ℝ) * log 2 := by
    have hh := OracleInput.accuracy_scale (n := L) zero_lt_one
      (show (1 : ℝ) ≤ 1 * (M : ℝ) by simpa using hM')
    rw [div_one] at hh
    simpa only [log_pow] using log_le_log hn' hh
  have hi : (scale L M : ℝ) * log 2 ≤ log (2 * L / (M:ℝ)⁻¹) := by
    have hm : (2:ℝ)^(L*M).log2 ≤ (L:ℝ) * M := by
      exact_mod_cast Nat.log2_self_le (Nat.mul_pos hn hM).ne'
    rw [← log_pow, scale, pow_succ', div_inv_eq_mul, mul_assoc]
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_left hm (by norm_num))
  unfold a w n
  rw [Nat.cast_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ h, le_div_iff₀ h, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left lo (by positivity),
    mul_le_mul_of_nonneg_left hi (by positivity)⟩

/-- A fixed positive digit multiplier always ends up on the short branch.
The printed width on the right uses a real multiplier K / log 2. -/
theorem binary_window (hK : 0 < K) (hM : 0 < M) :
    ∀ᶠ L : ℕ in atTop,
      let n := (↑(L * L) : ℝ)
      let a := K / log 2
      let w := rows L K M
      w = K * scale (L*L) M ∧ 1 ≤ w ∧ w ≤ L/4 ∧
      a * log n ≤ (w : ℝ) ∧ w ≤ printed L a (M:ℝ)⁻¹ := by
  have ha : 0 < K / log 2 := div_pos (Nat.cast_pos.mpr hK) (log_pos (by norm_num))
  have he : 0 < (M:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have he' : (M:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  filter_upwards [eventual_window ha he he', eventually_ge_atTop 1] with L hw hL
  intro n a w
  obtain ⟨hlo,hhi⟩ := scale_bounds (Nat.mul_pos hL hL) hM K
  have h : K * scale (L*L) M ≤ printed L a (M:ℝ)⁻¹ := by
    rw [hw.1]
    exact Nat.cast_le.mp (hhi.trans (Nat.le_ceil _))
  have hshort := h.trans hw.2.2
  have heq : w = K * scale (L*L) M := if_pos hshort
  rw [heq]
  exact ⟨rfl,Nat.mul_pos hK (OracleInput.scale_pos _ _),hshort,hlo,h⟩

theorem binary_limit (hK : 0 < K) (hM : 0 < M) :
    Tendsto (fun L : ℕ => (rows L K M : ℝ) / log (↑(L*L) : ℝ))
      atTop (𝓝 (K / log 2)) := by
  have ha : 0 < K / log 2 := div_pos (Nat.cast_pos.mpr hK) (log_pos (by norm_num))
  have he : 0 < (M:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have he' : (M:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  have hs : ∀ᶠ L : ℕ in atTop, 0 < log (↑(L*L) : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    exact log_pos (by exact_mod_cast (show 1 < L*L by nlinarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (width_limit ha he he') ?_ ?_
  · filter_upwards [hs, binary_window hK hM] with L hp hw
    exact (le_div_iff₀ hp).mpr hw.2.2.2.1
  · filter_upwards [hs, binary_window hK hM] with L hp hw
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hw.2.2.2.2) hp.le

end
end Paper.NewMain
