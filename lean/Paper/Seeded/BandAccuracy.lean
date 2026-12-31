import Paper.Seeded.AdaptiveWindow

/-!
# From the sharp bound to a constant expected loss threshold

ArXiv Methods, Eq. (11a), and the last paragraph of the supplement's
"sm:bands". The losses require only K log(2/ε), whereas the window uses
K log(2n/ε). The same K works for every lattice size and tolerance.
The fallback to full history is exact. All statements here are before
numerical rounding and concern the fixed circuit ensemble of Paper.Seeded.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandAccuracy

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.HaarMeasure Paper.Seeded.MainTheorems
open Paper.Seeded.AdaptiveWindow Paper.Seeded.ChannelsConcrete

noncomputable section

/-- The retained-site form of Eq. (11a). Both circuits and masks are
averaged *after* taking total variation. -/
def RefinedBound (d : ℕ) (c C : ℝ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
    (∫ U, (∑ S : Finset (Site L), maskWeight γ S *
      tv (marginalDist (circuitBorn L d U) (univ \ S))
         (rowSampler (circuitBorn L d U) (univ \ S) w))
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
    C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ)))

/-- Mean TV between the actual noisy output law and the sampler's output
law after averaging independent masks and filling with fair bits. -/
def filledError (L d w : ℕ) (γ : ℝ) : ℝ :=
  ∫ U, tv
    (push (fun S : Finset (Site L) => maskWeight γ S)
      (fun S => push (marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
    (push (fun S : Finset (Site L) => maskWeight γ S)
      (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))
    ∂circuitHaar (Fin (circuitEdges L d).length)

theorem filled_le_retained (L d w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    filledError L d w γ ≤ retainedError L d w γ := by
  rw [retainedError_integral]
  exact integral_mono (integrable_tv_depol_out w hγ hγ')
    (integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _)
    (fun U => depol_tv_le_retained w hγ hγ' U)

/-- Adaptive width and the retained and filled guarantees at the refined
loss threshold. Reserving ε/2 leaves room for a separate rounding proof. -/
def RefinedAccuracy (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    K * log (2 / ε) ≤ ↑(L*L) * γ →
    let w := window L (K * log (2 * ↑(L*L) / ε))
    filledError L d w γ ≤ retainedError L d w γ ∧ retainedError L d w γ ≤ ε / 2

variable {d : ℕ} {c C : ℝ}

/-- A common factor absorbs the prefactor C into log(2z/ε), uniformly
for z ≥ 1. Use z = n for distance and z = 1 for losses. -/
def scale (c C : ℝ) : ℝ := (1 + max (log (2*C)) 0 / log 2) / c

theorem scale_pos (hc : 0 < c) (C : ℝ) : 0 < scale c C := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  exact div_pos (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (le_max_right _ _) h₂.le)) hc

private theorem one_term (hc : 0 < c) (hC : 0 < C)
    {z ε t : ℝ} (hz : 1 ≤ z) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : scale c C * log (2*z/ε) ≤ t) :
    C*z * exp (-c*t) ≤ ε/4 := by
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlo : log 2 ≤ log (2*z/ε) :=
    log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hfac : log (2*C) ≤ (max (log (2*C)) 0 / log 2) * log (2*z/ε) := by
    refine (le_max_left _ 0).trans ?_
    exact (div_mul_cancel₀ _ h₂.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hlo (div_nonneg (le_max_right _ _) h₂.le))
  have hlog : log (4 * (C*z) / ε) ≤ c*t := by
    rw [show 4 * (C*z) / ε = (2*C)*(2*z/ε) by ring,
      log_mul (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_left ht hc.le
    rw [← mul_assoc, scale, mul_div_cancel₀ _ hc.ne', add_mul, one_mul] at hm
    linarith
  have h := (div_le_iff₀ he).mp ((log_le_iff_le_exp (by positivity)).mp hlog)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

/-- The two exponential terms each cost at most ε/4. The second one
has no n factor. -/
theorem refined_budget (hc : 0 < c) (hC : 0 < C)
    {n ε w μ : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : scale c C * log (2*n/ε) ≤ w) (hμ : scale c C * log (2/ε) ≤ μ) :
    C * (n * exp (-c*w) + exp (-c*μ)) ≤ ε/2 := by
  have hw' := one_term hc hC hn he he' hw
  have hμ' := one_term hc hC (show (1 : ℝ) ≤ 1 from le_rfl) he he'
    (show scale c C * log (2*1/ε) ≤ μ by simpa only [mul_one] using hμ)
  linarith

/-- Apply the sharp estimate at the rounded-up width, or take the full
history on grids where the proposed width is too large. -/
theorem at_scale (hc : 0 < c) (hC : 0 < C) (hB : RefinedBound d c C) :
    RefinedAccuracy d (scale c C) := by
  intro L ε γ hL he he' hg hg' hμ w
  refine ⟨filled_le_retained L d w hg hg', ?_⟩
  unfold w window
  split
  · rename_i hw
    rw [retainedError_integral]
    have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
    exact (hB L _ γ hL hw hg hg').trans (refined_budget hc hC hn he he' (Nat.le_ceil _) hμ)
  · simpa [retainedError, maskError_full] using (show (0:ℝ) ≤ ε/2 by positivity)

theorem refined_to_accuracy (hc : 0 < c) (hC : 0 < C) (hB : RefinedBound d c C) :
    ∃ K : ℝ, 0 < K ∧ RefinedAccuracy d K :=
  ⟨scale c C, scale_pos hc C, at_scale hc hC hB⟩

/-! ## Transfer to a homogeneous final readout (sm:thm:channel)

The existing Haar-rotation reduction takes the retained-site error before
any filling. The comparison therefore also holds for biased filling. -/

theorem refined_channel_bound (hd : 2 ≤ d) (hB : RefinedBound d c C) (N : QubitChannel)
    {L w : ℕ} (hL : 2 ≤ L) (hw : w ≤ L / 4) :
    (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*gammaEff N))) := by
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  have hb := rate_bounds hl hlh hh
  refine (noisyCircuit_tv_reduction hL hd N w (integrable_tv_channel N w)
    (fun S => integrable_tv_retained (univ \ S) w)).trans ?_
  exact (retainedError_integral L d w (gammaEff N)).le.trans
    (hB L w (gammaEff N) hL hw hb.1 hb.2.1)

theorem refined_channel_accuracy (hd : 2 ≤ d) {K : ℝ} (hA : RefinedAccuracy d K)
    (N : QubitChannel) {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : K * log (2 / ε) ≤ ↑(L*L) * gammaEff N) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε / 2 := by
  intro w
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  have hb := rate_bounds hl hlh hh
  exact (noisyCircuit_tv_reduction hL hd N w (integrable_tv_channel N w)
    (fun S => integrable_tv_retained (univ \ S) w)).trans
    (hA L ε (gammaEff N) hL he he' hb.1 hb.2.1 hμ).2

end
end Paper.Seeded.BandAccuracy
