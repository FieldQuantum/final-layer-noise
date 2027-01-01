import Paper.ReadoutSeeds

/-! Inverse-polynomial accuracy for the finite-seed sampler on SU(4) circuits. -/
set_option autoImplicit false
namespace Paper.InverseAccuracy
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.FinitePrecision Paper.SpecialUnitary

/-- A fixed positive rate eventually supports the short window at tolerance
`n ^ (-a) / 2`. The comparison with `(a + 2) * log n` absorbs the factor two. -/
theorem feasible_inverse_windows {K γ a : ℝ} (hK : 0 < K) (hγ : 0 < γ) (ha : 0 < a) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n : ℝ := ↑(L * L)
      let ε := n ^ (-a)
      let z := K * log (n / (ε / 2))
      2 ≤ L ∧ 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ ⌈z⌉₊ ∧ ⌈z⌉₊ ≤ L / 4 ∧ z ≤ n * γ := by
  obtain ⟨L₀, hL⟩ := Consequences.feasible_windows (show 0 < K * (a + 2) by positivity)
    hγ zero_lt_one le_rfl
  refine ⟨L₀, ?_⟩
  intro L hge n ε z
  have hw := hL L hge
  simp only [div_one] at hw
  obtain ⟨h2, _, hhi, hrate⟩ := hw
  have hn : 2 ≤ n := by unfold n; exact_mod_cast (show 2 ≤ L * L by nlinarith)
  have hp : 0 < n := by linarith
  have hε : 0 < ε := rpow_pos_of_pos hp _
  have hε' : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr ha.le)
  have hz : z ≤ K * (a + 2) * log n := by
    unfold z ε
    rw [mul_assoc, log_div hp.ne' (by positivity), log_div hε.ne' (by norm_num), log_rpow hp]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [log_le_log (by norm_num) hn]
  have hpos : 1 < n / (ε / 2) := (lt_div_iff₀ (half_pos hε)).mpr (by linarith)
  exact ⟨h2, hε, hε', Nat.ceil_pos.mpr (mul_pos hK (log_pos hpos)),
    (Nat.ceil_mono hz).trans hhi, hz.trans hrate⟩

/-- For every fixed nonunital channel and real exponent `a > 0`, the mean TV
error of the full noisy output is eventually at most `n ^ (-a)` for `n = L²`.
The constant K depends only on depth. The size threshold may also depend on
the channel and exponent. The integral is over independent SU(4) Haar gates. -/
theorem eventual_nonunital :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ a : ℝ, 0 < a →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let n : ℝ := ↑(L * L)
          let ε := n ^ (-a)
          let z := K * log (n / (ε / 2))
          let w := AdaptiveWindow.window L z
          let b := coinBits (L * L) (ε / 2)
          let μ := productHaar (CircuitIndex L d)
          let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
            (ReadoutSeeds.law N w b (embed A))
          2 ≤ L ∧ w = ⌈z⌉₊ ∧ 1 ≤ w ∧ w ≤ L / 4 ∧ z ≤ n * gammaEff N ∧
            Integrable f μ ∧ (∫ A, f A ∂μ) ≤ n ^ (-a) := by
  obtain ⟨d₀, h16, h⟩ := ReadoutSeeds.channel_bound
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hbound⟩ := h d hd
  refine ⟨K, hK, fun N hN a ha => ?_⟩
  obtain ⟨L₀, hL⟩ := feasible_inverse_windows hK (nonunital_gammaEff_pos N hN) ha
  refine ⟨L₀, ?_⟩
  intro L hge n ε z w b μ f
  obtain ⟨h2, hε, hε', hlo, hhi, hrate⟩ := hL L hge
  have hw : w = ⌈z⌉₊ := if_pos hhi
  refine ⟨h2, hw, hw.symm ▸ hlo, hw.symm ▸ hhi, hrate, ?_⟩
  have hb := hbound L N ε h2 hε hε' hrate
  have he : 3 * ε / 4 ≤ ε := by linarith only [hε]
  exact ⟨hb.1, hb.2.trans he⟩

end Paper.InverseAccuracy
