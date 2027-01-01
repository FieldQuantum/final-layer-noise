import Paper.CyclePrecisionResult

/-!
# Accuracy quantifiers in arXiv Theorem 2

The printed rate uses log (1/ε) at a *fixed* accuracy. S1 uses log (2/ε)
with a single depth-dependent coefficient. The least factor for passing
between these rates on 0 < ε ≤ a is attained at the upper endpoint a < 1.
The counterexample below concerns implication between sufficient hypotheses
and makes no assertion of a necessary noise level for any algorithm.
-/

set_option autoImplicit false
namespace Paper.NewLogScale
open Real Filter
open scoped Topology
noncomputable section

variable {K a ε γ : ℝ} {n : ℕ}

/-- The coefficient depends only on the original constant and the chosen accuracy cap. -/
def coefficient (K a : ℝ) : ℝ := K * log (2/a) / log (1/a)

private theorem positive_log (he : 0 < ε) (he1 : ε < 1) : 0 < log (1/ε) :=
  log_pos ((lt_div_iff₀ he).mpr (by simpa using he1))

private theorem split_log (he : 0 < ε) : log (2/ε) = log 2 + log (1/ε) := by
  rw [show (2:ℝ)/ε = 2 * (1/ε) by ring, log_mul (by norm_num) (by positivity)]

/-- Exact conversion if ε is fixed before choosing the constant. -/
theorem fixed (hK : 0 < K) (he : 0 < ε) (he1 : ε < 1) :
    0 < coefficient K ε ∧ coefficient K ε * log (1/ε) = K * log (2/ε) := by
  have hp := positive_log he he1
  have h₂ : 0 < log (2/ε) := by
    rw [split_log he]
    exact add_pos (log_pos (by norm_num)) hp
  exact ⟨div_pos (mul_pos hK h₂) hp, div_mul_cancel₀ _ hp.ne'⟩

/-- One coefficient suffices for all accuracies at or below any fixed cap a < 1. -/
theorem capped (hK : 0 < K) (ha : 0 < a) (ha1 : a < 1) :
    0 < coefficient K a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ a →
      K * log (2/ε) ≤ coefficient K a * log (1/ε) := by
  obtain ⟨hc, hh⟩ := fixed hK ha ha1
  rw [split_log ha] at hh
  have hCK : K ≤ coefficient K a := by
    apply le_of_mul_le_mul_right _ (positive_log ha ha1)
    rw [hh]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (log_pos (by norm_num)).le) hK.le
  refine ⟨hc, fun ε he hea => ?_⟩
  have hm := log_le_log (one_div_pos.mpr ha) (one_div_le_one_div_of_le he hea)
  rw [split_log he]
  linarith only [hh, mul_nonneg (sub_nonneg.mpr hCK) (sub_nonneg.mpr hm)]

/-- Optimality is for this scalar comparison, without a claim of algorithmic optimality. -/
theorem capped_iff (hK : 0 < K) (ha : 0 < a) (ha1 : a < 1) (A : ℝ) :
    (∀ ε : ℝ, 0 < ε → ε ≤ a → K * log (2/ε) ≤ A * log (1/ε)) ↔
    coefficient K a ≤ A := by
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ (positive_log ha ha1)
    rw [(fixed hK ha ha1).2]
    exact h a ha le_rfl
  · intro h ε he hea
    exact ((capped hK ha ha1).2 ε he hea).trans
      (mul_le_mul_of_nonneg_right h (positive_log he (hea.trans_lt ha1)).le)

/-- Translate the printed rate into the exact premise of the sampler. -/
theorem sufficient_capped (hK : 0 < K) (ha : 0 < a) (ha1 : a < 1)
    (he : 0 < ε) (hea : ε ≤ a) (hn : 0 < n)
    (hr : coefficient K a * log (1/ε) / n ≤ γ) :
    CyclePrecision.Sufficient K n γ ε := by
  left
  rw [mul_comm (n:ℝ)]
  exact ((capped hK ha ha1).2 ε he hea).trans ((div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hr)

theorem sufficient_fixed (hK : 0 < K) (he : 0 < ε) (he1 : ε < 1) (hn : 0 < n)
    (hr : coefficient K ε * log (1/ε) / n ≤ γ) :
    CyclePrecision.Sufficient K n γ ε :=
  sufficient_capped hK he he1 he le_rfl hn hr

/-- For two or more sites the alternate size-dependent premise does not
extend the range of the sharper sufficient bound. -/
theorem sufficient_iff (hK : 0 < K) (he : 0 < ε) (hn : 2 ≤ n) :
    CyclePrecision.Sufficient K n γ ε ↔ K * log (2/ε) ≤ (n:ℝ) * γ := by
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, Or.inl⟩
  rintro (hr | hr)
  · exact hr
  · rw [mul_comm (n:ℝ)]
    exact (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (div_le_div_of_nonneg_right hn₂ he.le)) hK.le).trans
      ((div_le_iff₀ (by linarith : (0:ℝ) < n)).mp hr)

/-- A single positive expected loss count separates the hypotheses for
every proposed coefficient once the target error is close enough to one. -/
theorem uniform_gap (hK : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ A : ℝ, ∀ᶠ ε : ℝ in 𝓝[<] 1,
      0 < ε ∧ ε < 1 ∧ A * log (1/ε) < r ∧ r < K * log (2/ε) := by
  obtain ⟨r, hr, hs⟩ := exists_between
    (lt_min zero_lt_one (mul_pos hK (log_pos (show (1:ℝ) < 2 by norm_num))))
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp hs
  refine ⟨r, hr, hr₁, fun A => ?_⟩
  have hc : ContinuousAt (fun ε : ℝ => A * log (1/ε)) 1 :=
    continuousAt_const.mul ((continuousAt_const.div continuousAt_id one_ne_zero).log
      (by norm_num))
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[<] 1, A * log (1/ε) < r :=
    (hc.eventually_lt continuousAt_const (by simpa using hr)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 < ε :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ ε : ℝ in 𝓝[<] 1, ε < 1 := self_mem_nhdsWithin
  filter_upwards [hpos, hlt, hsmall] with ε he he1 hh
  refine ⟨he, he1, hh, hr₂.trans ?_⟩
  rw [split_log he]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (positive_log he he1)) hK

theorem no_uniform (hK : 0 < K) :
    ¬ ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 → K * log (2/ε) ≤ A * log (1/ε) := by
  rintro ⟨A,h⟩
  obtain ⟨r, _, _, gap⟩ := uniform_gap hK
  obtain ⟨ε, he, he1, ha, hb⟩ := (gap A).exists
  exact not_le_of_gt (ha.trans hb) (h ε he he1)

/-- The scalar separation persists at physical rates r/n on all grids
with n ≥ 2, including when both sufficient rate premises are available. -/
theorem rate_counterexample (hK : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ A : ℝ, ∀ᶠ ε : ℝ in 𝓝[<] 1,
      0 < ε ∧ ε < 1 ∧ ∀ n : ℕ, 2 ≤ n →
        0 < r/n ∧ r/n < 1 ∧ A * log (1/ε) / n < r/n ∧
        ¬ CyclePrecision.Sufficient K n (r/n) ε := by
  obtain ⟨r, hr, hr₁, gap⟩ := uniform_gap hK
  refine ⟨r, hr, hr₁, fun A => ?_⟩
  filter_upwards [gap A] with ε h
  obtain ⟨he, he1, ha, hb⟩ := h
  refine ⟨he, he1, fun n hn => ?_⟩
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  refine ⟨div_pos hr hn₀, (div_lt_one hn₀).mpr (by linarith),
    div_lt_div_of_pos_right ha hn₀, ?_⟩
  rw [sufficient_iff hK he hn, mul_div_cancel₀ _ hn₀.ne']
  exact not_le_of_gt hb

/-- For every fixed size n ≥ 2, uniform implication of the sampler's rate
hypothesis over a family of errors is equivalent to a cap strictly below one.
The reverse implication even gives the same coefficient across all sizes. -/
theorem uniform_sufficient_iff (hK : 0 < K) (hn : 2 ≤ n) {E : Set ℝ}
    (hE : E ⊆ Set.Ioo (0:ℝ) 1) :
    (∃ A : ℝ, 0 < A ∧ ∀ ε ∈ E, ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      A * log (1/ε) / n ≤ γ → CyclePrecision.Sufficient K n γ ε) ↔
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ ε ∈ E, ε ≤ a := by
  constructor
  · rintro ⟨A, _, h⟩
    obtain ⟨r, _, _, gap⟩ := rate_counterexample hK
    obtain ⟨b, hb, hsep⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (gap A)
    refine ⟨max b (1/2), lt_max_of_lt_right (by norm_num),
      max_lt hb (by norm_num), fun ε hε => ?_⟩
    by_contra! ha
    have hεb : ε ∈ Set.Ioo b 1 := ⟨(le_max_left _ _).trans_lt ha, (hE hε).2⟩
    obtain ⟨h₀,h₁,hγ,hbad⟩ := (hsep hεb).2.2 n hn
    exact hbad (h ε hε (r/n) h₀.le h₁.le hγ.le)
  · rintro ⟨a, ha, ha1, h⟩
    exact ⟨coefficient K a, (capped hK ha ha1).1, fun ε hε _ _ _ hr =>
      sufficient_capped hK ha ha1 (hE hε).1 (h ε hε) (by omega) hr⟩

/-- For the common choice ε ≤ 1/2 the least coefficient for the scalar
comparison is exactly twice the S1 constant. -/
theorem half_iff (hK : 0 < K) (A : ℝ) :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → K * log (2/ε) ≤ A * log (1/ε)) ↔ 2*K ≤ A := by
  have h : (0:ℝ) < 1/2 := by norm_num
  have hu : (1:ℝ)/2 < 1 := by norm_num
  have hcoeff : coefficient K (1/2) = 2*K := by
    apply mul_right_cancel₀ (positive_log h hu).ne'
    rw [(fixed hK h hu).2, split_log h, show (1:ℝ)/(1/2) = 2 by norm_num]
    ring
  rw [capped_iff hK h hu, hcoeff]

end
end Paper.NewLogScale
