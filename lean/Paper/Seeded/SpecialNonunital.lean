import Paper.Seeded.ArxivTwo

/-!
# Nonunital readout on the independent SU(4) ensemble

The final sentence of the main-text corollary "cor:readout" and its
generalization in SM S5. The depth threshold and K are chosen before the
channel and requested accuracy. The lower size cutoff may depend on both.
The TV error here is for the finite data model of Paper.Seeded.Readout.
-/

set_option autoImplicit false
namespace Paper.Seeded.SpecialNonunital

open Real MeasureTheory Filter Asymptotics
open Paper.Seeded.Circuit Paper.Seeded.SpecialHaar Paper.Seeded.ChannelsConcrete Paper.Seeded.AdaptiveWindow
open Paper.Seeded.FinitePrecision Paper.Seeded.Consequences Paper.Seeded.Readout

/-- At inverse-polynomial accuracy, the required expected number of losses
and the unrounded window length have different logarithmic coefficients. -/
theorem inverse_scale {K a n : ℝ} (hK : 0 < K) (ha : 0 < a) (hn : 2 ≤ n) :
    let ε := n ^ (-a)
    0 < ε ∧ ε ≤ 1 ∧ 1 ≤ ⌈K * log (2*n/ε)⌉₊ ∧
      K * log (2/ε) ≤ K * (a + 1) * log n ∧
      K * log (2*n/ε) ≤ K * (a + 2) * log n := by
  intro ε
  have hn0 : 0 < n := by linarith
  have he : 0 < ε := rpow_pos_of_pos hn0 _
  have he' : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ n)
    (neg_nonpos.mpr ha.le)
  have hlog : log ε = -a * log n := log_rpow hn0 (-a)
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2) hn
  refine ⟨he, he', Nat.ceil_pos.mpr
    (mul_pos hK (log_pos ((lt_div_iff₀ he).mpr (by linarith)))), ?_, ?_⟩
  · rw [log_div (by norm_num) he.ne', hlog, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith
  · rw [log_div (by positivity) he.ne', log_mul (by norm_num) hn0.ne', hlog, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith

/-- Every fixed nonunital channel suffices for any inverse-polynomial
mean TV accuracy on all sufficiently large grids. In this regime the
short window is used, without invoking full history. -/
theorem inverse_polynomial :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ N : QubitChannel, applyChannel N 1 ≠ 1 → ∀ a : ℝ, 0 < a →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let n : ℝ := ↑(L * L)
          let ε := n ^ (-a)
          let w := ⌈K * log (2*n/ε)⌉₊
          let b := coinBits (L * L) (ε/2)
          let μ := circuitSU (Fin (circuitEdges L d).length)
          K * log (2/ε) ≤ n * gammaEff N ∧ 1 ≤ w ∧ w ≤ L/4 ∧
            Integrable (error L d N w b) μ ∧ (∫ U, error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀, h16, h⟩ := Paper.Seeded.ArxivTwo.channel
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K,hK,hchannel⟩ := h d hd
  refine ⟨K,hK,fun N hN a ha => ?_⟩
  obtain ⟨L₀,hL⟩ := feasible_windows (show 0 < K*(a+2) by positivity)
    (nonunital_gammaEff_pos N hN) (show (0:ℝ) < 1 by norm_num) le_rfl
  refine ⟨L₀, ?_⟩
  intro L hge n ε w b μ
  have hw := hL L hge
  dsimp only at hw
  rw [div_one] at hw
  obtain ⟨h2, _, hshort, hrate⟩ := hw
  have hn : 2 ≤ n := by unfold n; exact_mod_cast show 2 ≤ L*L by nlinarith
  obtain ⟨he,he',hw1,hr,hz⟩ := inverse_scale hK ha hn
  have hw2 : ⌈K * log (2*n/ε)⌉₊ ≤ L/4 := (Nat.ceil_mono hz).trans hshort
  have hgood : K * log (2/ε) ≤ n * gammaEff N :=
    hr.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK.le)
      (log_nonneg (by linarith : 1 ≤ n))).trans hrate)
  refine ⟨hgood, hw1, hw2, ?_⟩
  have hfinal := hchannel L N ε h2 he he' hgood
  dsimp only at hfinal
  rw [window, if_pos hw2] at hfinal
  exact hfinal

/-- Split the loss budget in half for log 2 and log(1/ε). Only the
latter depends on the requested accuracy. -/
theorem sublinear_rate {K γ : ℝ} (hK : 0 < K) (hg : 0 < γ) {ε : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 < ε n)
    (ho : (fun n : ℕ => log (1 / ε n)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, K * log (2 / ε n) ≤ (n : ℝ) * γ := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (K * log 2 / (γ/2))
  filter_upwards [he, ho.def (div_pos (half_pos hg) hK), eventually_ge_atTop n₀]
    with n hn hs hlarge
  have hconst : K * log 2 ≤ n * (γ/2) :=
    (div_le_iff₀ (half_pos hg)).mp (hn₀.le.trans (Nat.cast_le.mpr hlarge))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have hs' := (le_abs_self _).trans hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hK] at hs'
  rw [show 2 / ε n = 2 * (1 / ε n) by ring, log_mul (by norm_num) (by positivity)]
  linarith

/-- The SM S5 extension to log(1/ε(n)) = o(n), with the adaptive window
on squares n = L². Here the full-history branch may still be necessary. -/
theorem sublinear :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ N : QubitChannel, applyChannel N 1 ≠ 1 → ∀ ε : ℕ → ℝ,
        (∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1) →
        (fun n : ℕ => log (1 / ε n)) =o[atTop] (fun n : ℕ => (n : ℝ)) →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let n := L*L
          let w := window L (K * log (2 * ↑n / ε n))
          let b := coinBits n (ε n / 2)
          let μ := circuitSU (Fin (circuitEdges L d).length)
          K * log (2 / ε n) ≤ ↑n * gammaEff N ∧
          Integrable (error L d N w b) μ ∧ (∫ U, error L d N w b U ∂μ) ≤ ε n := by
  obtain ⟨d₀,h16,h⟩ := Paper.Seeded.ArxivTwo.channel
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,hchannel⟩ := h d hd
  refine ⟨K,hK,fun N hN ε he ho => ?_⟩
  have hr := sublinear_rate hK (nonunital_gammaEff_pos N hN) (he.mono fun _ h => h.1) ho
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (he.and hr)
  refine ⟨max 2 n₀, fun L hL => ?_⟩
  obtain ⟨h2,hge⟩ := max_le_iff.mp hL
  obtain ⟨⟨hp,hb⟩,hgood⟩ := hn₀ (L*L) (hge.trans (Nat.le_mul_self L))
  exact ⟨hgood, hchannel L N _ h2 hp hb hgood⟩

end Paper.Seeded.SpecialNonunital
