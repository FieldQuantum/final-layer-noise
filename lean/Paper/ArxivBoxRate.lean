import Paper.ArxivRectangle
import Paper.CycleCircuitExposedRate

/-!
# SM S3, absorbing artificial sides

The depth threshold is V2's local suppression threshold. Both width
choices use the same estimate whenever d ≤ K⁴. The little-o threshold
is uniform in K, the lattice, both masks and the copy.
-/

set_option autoImplicit false
namespace Paper.ArxivBox
open Real Filter
open Paper.ArxivRectangle (Regime ratio_bound ratio)
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.CycleCircuit.Exposed (log_six large)

variable {d K k b : ℕ}

theorem log_width (hd : threshold ≤ d) (hm : d ≤ K^4) :
    log (d:ℝ) ≤ 4 * log (K:ℝ) := by
  have h₀ : 0 < d := lt_of_lt_of_le (by decide) (depth_large hd)
  have h : (d:ℝ) ≤ (K:ℝ)^4 := by exact_mod_cast hm
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h

theorem width_large (hd : threshold ≤ d) (hm : d ≤ K^4) :
    250000 ≤ K ∧ 250000 ≤ log (K:ℝ) := by
  have hl : 250000 ≤ log (K:ℝ) := by linarith [log_large hd, log_width hd hm]
  have hp : 0 < K := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by decide)] at hm
    have := depth_large hd
    omega
  have hk := log_le_sub_one_of_pos (by positivity : (0:ℝ) < K)
  exact ⟨by exact_mod_cast (by linarith : (250000:ℝ) ≤ K), hl⟩

/-- Estimate the real denominator K/4 − 1 by K/8. -/
theorem ratio_bound_le (hK : 16 ≤ K) (hl : 1 ≤ log (K : ℝ)) :
    ratio_bound K ≤ 1200 * log (K : ℝ) / K := by
  have hp : (0 : ℝ) < K := by positivity
  have hlog : 0 < log (K : ℝ) := by linarith
  unfold ratio_bound
  apply max_le
  · exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hnum : log (9 * (K : ℝ)^2) ≤ 4 * log (K : ℝ) := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    have h₉ : log 9 ≤ log (K:ℝ) :=
      log_le_log (by norm_num) (by exact_mod_cast (by omega : 9 ≤ K))
    linarith
  have hden : (K : ℝ) / 8 ≤ (K:ℝ)/4 - 1 := by
    linarith [show (16:ℝ) ≤ K by exact_mod_cast hK]
  calc
    _ ≤ (4 * log (K : ℝ)) / ((K : ℝ) / 8) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 32 * log (K : ℝ) / K := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hp.le

theorem rate (hd : threshold ≤ d) (hm : d ≤ K^4) (hk : 1 ≤ k) (h : Regime K k b) :
    (b:ℝ) * log d / k ≤ 4800 * log (K:ℝ)^2 / K := by
  obtain ⟨hK,hl⟩ := width_large hd hm
  have hr := (ratio (by omega : 8 ≤ K) hk h).trans (ratio_bound_le (by omega) (by linarith))
  have hlog : 0 ≤ log (K:ℝ) := by linarith
  calc
    _ = (b:ℝ) / k * log d := by ring
    _ ≤ (1200 * log (K:ℝ) / K) * (4 * log (K:ℝ)) :=
      mul_le_mul hr (log_width hd hm) (by linarith [log_large hd]) (by positivity)
    _ = _ := by ring

/-- Quantify over ε before the depth and **all** permitted widths and counts. -/
theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ K k b : ℕ, d ≤ K^4 → 1 ≤ k → Regime K k b →
      (b:ℝ) * log d / k ≤ ε := by
  have h := (isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < ε / 4800 by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  filter_upwards [eventually_ge_atTop threshold, eventually_ge_atTop (m^4+1)]
    with d hd hd' K k b hw hk hr
  have hK : m ≤ K := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn.le 4
    omega
  have hp : (0:ℝ) < K := by
    have := (width_large hd hw).1
    positivity
  have hs := hm K hK
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log (K:ℝ))), abs_of_pos hp] at hs
  refine (rate hd hw hk hr).trans ((div_le_iff₀ hp).mpr ?_)
  linarith only [hs]

/-- The local threshold suffices for a numerical margin in the exponent. -/
theorem small (hd : threshold ≤ d) (hm : d ≤ K^4) (hk : 1 ≤ k) (h : Regime K k b) :
    (b:ℝ) * log d / k ≤ 1 / 100000000000 := by
  obtain ⟨hK,hl⟩ := width_large hd hm
  have hp : (0:ℝ) < K := by positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 250000) hl 4) (sq_nonneg (log (K:ℝ)))
  have h₂ := log_six hp (by linarith)
  refine (rate hd hm hk h).trans ((div_le_iff₀ hp).mpr ?_)
  linarith only [h₁,h₂,hp]

/-- Keep the factor k for the enlarged-width argument in SM S3. -/
theorem absorb (hd : threshold ≤ d) (hm : d ≤ K^4) (hk : 1 ≤ k) (h : Regime K k b) :
    2*b ≤ k ∧
    250000 * (1 + (b:ℝ)*d*log d) - (1/23040:ℝ)*d*k ≤ -(1/46080:ℝ)*d*k := by
  have h₁ := (div_le_iff₀ (by positivity : (0:ℝ) < k)).mp (small hd hm hk h)
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ log (d:ℝ) by linarith [log_large hd])
    (Nat.cast_nonneg (α := ℝ) b)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) d)
  have h₄ := mul_le_mul (large hd) (show (1:ℝ) ≤ k by exact_mod_cast hk)
    (by norm_num) (by positivity)
  exact ⟨by exact_mod_cast (by linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) k] : 2*(b:ℝ) ≤ k),
    by linarith only [h₃,h₄]⟩

/-- The normalized boundary term and the margin in SM lines 1173–1178. -/
theorem margin (hd : threshold ≤ d) (hm : d ≤ K^4) (hk : 1 ≤ k) (h : Regime K k b) :
    (b:ℝ)*d*log d / ((d:ℝ)*k) = (b:ℝ)*log d / k ∧
    250000 / ((d:ℝ)*k) + 250000 * ((b:ℝ)*log d / k) ≤ (1/23040:ℝ)/2 := by
  have hd' : 1 ≤ d := le_trans (by decide) (depth_large hd)
  have hd₀ : (0:ℝ) < d := by positivity
  have hk₀ : (0:ℝ) < k := by positivity
  have he := (absorb hd hm hk h).2
  have eq : (b:ℝ)*d*log d / ((d:ℝ)*k) = (b:ℝ)*log d / k := by
    field_simp
    ring
  refine ⟨eq,?_⟩
  rw [← eq,← mul_div_assoc,← add_div,div_le_iff₀ (mul_pos hd₀ hk₀)]
  linarith only [he]

end Paper.ArxivBox
