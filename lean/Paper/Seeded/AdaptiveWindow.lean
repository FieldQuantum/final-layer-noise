import Paper.Seeded.MainTheorems
import FinalLayer.Window

/-! The implementation choice in main.tex, Section III. Use all preceding rows if the
logarithmic window exceeds the small-window range of the decay theorem. -/
set_option autoImplicit false
namespace Paper.Seeded.AdaptiveWindow
open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.HaarMeasure Paper.Seeded.MainTheorems Paper.Seeded.ChannelsConcrete
noncomputable section

/-- Exact at every output, even when a prefix has probability zero. -/
theorem full_history {L w : ℕ} (hw : L ≤ w)
    {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (T : Finset (Site L)) : rowSampler p T w = marginalDist p T := by
  have hwin (s : Site L) : windowOf w s = pastOf s := by
    apply filter_true_of_mem
    intro j _
    have := s.1.2
    omega
  funext z
  have h := exact_prefix_prod hp hs T (L * L) le_rfl (pad T z)
  rw [prefixSites_full, inter_univ] at h
  simpa only [rowSampler, retainedWindow, hwin, marginalDist] using h

def window (L : ℕ) (z : ℝ) : ℕ :=
  if ⌈z⌉₊ ≤ L / 4 then ⌈z⌉₊ else L

theorem window_le (L : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (window L z : ℝ) ≤ 4 * (z + 1) := by
  have h := Nat.ceil_lt_add_one hz
  unfold window
  split
  · linarith
  · rename_i hgt
    have hL : (L : ℝ) < 4 * (⌈z⌉₊ : ℝ) := by exact_mod_cast (show L < 4 * ⌈z⌉₊ by omega)
    linarith

/-- The exponential factor in an arithmetic cost estimate, with an integer polynomial
degree depending only on the cost coefficient, depth and window constant. -/
theorem strip_factor {a K x : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hx : 1 ≤ x)
    (L d : ℕ) :
    let w := window L (K * log x)
    exp (a * d * ((w : ℝ) + 2 * d + 1)) ≤
      exp (a * d * (5 + 2 * d)) * x ^ ⌈a * d * (4 * K)⌉₊ := by
  intro w
  have hw : (w : ℝ) + 2 * d + 1 ≤ 4 * K * log x + (5 + 2 * d) := by
    have hb : (w : ℝ) ≤ 4 * (K * log x + 1) := window_le L (mul_nonneg hK (log_nonneg hx))
    linarith
  apply (polynomial_cost (a := a * d) (by positivity) (by linarith) hw).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)

/-- Averaging order is explicit. First draw a Haar circuit for a given mask. -/
def maskError (L d w : ℕ) (S : Finset (Site L)) : ℝ :=
  ∫ U, tv (marginalDist (circuitBorn L d U) (univ \ S))
    (rowSampler (circuitBorn L d U) (univ \ S) w) ∂circuitHaar (Fin (circuitEdges L d).length)

def retainedError (L d w : ℕ) (γ : ℝ) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S * maskError L d w S

theorem maskError_nonneg (L d w : ℕ) (S : Finset (Site L)) : 0 ≤ maskError L d w S :=
  integral_nonneg fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem retainedError_integral (L d w : ℕ) (γ : ℝ) :
    retainedError L d w γ =
    ∫ U, (∑ S : Finset (Site L), maskWeight γ S *
      tv (marginalDist (circuitBorn L d U) (univ \ S))
         (rowSampler (circuitBorn L d U) (univ \ S) w))
      ∂circuitHaar (Fin (circuitEdges L d).length) := by
  rw [integral_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _]
  exact sum_congr rfl fun S _ => (integral_const_mul _ _).symm

theorem maskError_full (L d : ℕ) (S : Finset (Site L)) : maskError L d L S = 0 := by
  have he (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :=
    full_history le_rfl (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) (univ \ S)
  simp [maskError, he, tv]

/-- A uniform accuracy statement with no upper bound on the requested logarithmic width. -/
def RateGuarantee (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L * L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    K * log (↑(L * L) / ε) ≤ ↑(L * L) * γ →
    retainedError L d (window L (K * log (↑(L * L) / ε))) γ ≤ ε / 2

theorem adaptive_retained :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ RateGuarantee d K := by
  obtain ⟨d₀, h16, h⟩ := concrete_theorem1_retained
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨_, _, K, _, _, hK, hbd⟩ := h d hd
  refine ⟨K, hK, fun L ε γ hn hε hε' hγ hγ' hr => ?_⟩
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  unfold window
  split
  · rename_i hw
    rw [retainedError_integral]
    exact (hbd L _ γ hL hw hγ hγ').2.2 ε (by exact_mod_cast hn) hε hε' (Nat.le_ceil _) hr
  · simpa [retainedError, maskError_full] using (show (0 : ℝ) ≤ ε / 2 by positivity)

/-- The same K works for the actual noisy channel output after rotation and filling. -/
theorem adaptive_channel {d : ℕ} {K : ℝ} (hd : 2 ≤ d) (h : RateGuarantee d K)
    (N : QubitChannel) {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : K * log (↑(L * L) / ε) ≤ ↑(L * L) * gammaEff N) :
    let w := window L (K * log (↑(L * L) / ε))
    (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε / 2 := by
  intro w
  obtain ⟨hl, hlh, hh⟩ := lam_bounds N
  have hb := rate_bounds hl hlh hh
  exact (noisyCircuit_tv_reduction hL hd N w (integrable_tv_channel N w)
    (fun S => integrable_tv_retained (univ \ S) w)).trans
    (h L ε (gammaEff N) (by nlinarith) hε hε' hb.1 hb.2.1 hr)

end
end Paper.Seeded.AdaptiveWindow
