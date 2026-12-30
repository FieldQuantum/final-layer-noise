import Paper.OperationalUniformLower
import Paper.OperationalUniformComparison

/-! # Necessary and sufficient criterion at sufficiently large logarithmic depth

The converse concerns the actual average error of the independent
fair-bit sampler. It places no restriction on other sampling algorithms.
A vanishing readout probability alone is insufficient in the discussion
of S8. The expected number of replacements must tend to infinity.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Filter Topology Real Paper.AllToAll
noncomputable section

variable {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {γ : ι → ℝ} {b : ℝ}

theorem mean_exp_lower {N D : ℕ} (he : Even N) (hn : 2 ≤ N) (hd : 0 < D)
    {g : ℝ} (h₀ : 0 ≤ g) (h₁ : g ≤ 1) (hg : g ≤ 1/2) :
    exp (-(2 * (N * g))) / 6 ≤ expectation D (noisyError (V := Fin N) h₀ h₁) := by
  have h := (RouteQuantifiers.noise_term_bounds N
    (show 0 ≤ 2*g by positivity) (by linarith)).1
  rw [show (N:ℝ) * (2*g) = 2 * (N*g) by ring,show 2*g/2 = g by ring] at h
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 6)).trans
    (mean_lower he hn hd h₀ h₁)

/-- Necessity holds at any sequence of eventually positive depths.
The rate need not be monotone, or even tend to zero. -/
theorem necessary_count (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, 0 < d i)
    (htv : Tendsto (fun i => expectation (d i)
      (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0)) :
    Tendsto (fun i => (n i : ℝ) * γ i) l atTop := by
  refine tendsto_atTop.mpr ?_
  intro A
  have hnr : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [he,hd,tendsto_atTop.mp hn 2,tendsto_atTop.mp hnr (2*A),
    htv.eventually_lt_const (show (0:ℝ) < exp (-(2*A))/6 by positivity)] with i hei hdi hni hai hti
  rcases le_total (γ i) (1/2) with h|h
  · have hlt := (mean_exp_lower hei hni hdi (h₀ i) (h₁ i) h).trans_lt hti
    have he' := exp_lt_exp.mp ((div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<6)).mp hlt)
    linarith
  · linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (n i))]

/-- Sufficiency retains any fixed logarithmic coefficient above 100,
even if the replacement count diverges slower than every logarithm. -/
theorem sufficient_count (hb : 100 < b) (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, b * log (n i) ≤ (d i : ℝ))
    (hr : Tendsto (fun i => (n i : ℝ) * γ i) l atTop) :
    Tendsto (fun i => expectation (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := min (δ / 2) (1/4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε' : ε < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hl : Tendsto (fun i => (b-100) * log (n i)) l atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop (by linarith)
  filter_upwards [he,hd,tendsto_atTop.mp hn 2,
    tendsto_atTop.mp hr (4 * log (1 / ε)),tendsto_atTop.mp hl (-100 * log ε)] with i hei hdi hni hri hli
  have hp : (0:ℝ) < n i := Nat.cast_pos.mpr (by omega)
  have hdepth : 100 * log (n i / ε) ≤ (d i : ℝ) := by
    rw [log_div hp.ne' hε.ne']
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mean_noisy_nonneg hei (d i) (h₀ i) (h₁ i))]
  exact (((uniform_sampling_log hei hni hε hε' hdepth).2 _ (h₀ i) (h₁ i)).2 hri).trans_lt hεδ

/-- At this depth the expected replacement count characterizes
convergence of the actual SU(4) mean TV to zero. -/
theorem mean_tv_iff (hb : 100 < b) (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, b * log (n i) ≤ (d i : ℝ)) :
    Tendsto (fun i => expectation (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) ↔
      Tendsto (fun i => (n i : ℝ) * γ i) l atTop := by
  refine ⟨necessary_count h₀ h₁ hn he ?_,sufficient_count hb h₀ h₁ hn he hd⟩
  filter_upwards [hd,tendsto_atTop.mp hn 2] with i h hni
  have hp : (1:ℝ) < n i := by exact_mod_cast (show 1 < n i by omega)
  exact Nat.cast_pos.mp ((mul_pos (by linarith : 0 < b) (log_pos hp)).trans_le h)

/-- The criterion for the experiment with the U(4) gate tape. -/
theorem haarMean_tv_iff (hb : 100 < b) (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, b * log (n i) ≤ (d i : ℝ)) :
    Tendsto (fun i => haarMean (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) ↔
      Tendsto (fun i => (n i : ℝ) * γ i) l atTop := by
  simp_rw [noisy_mean_eq]
  exact mean_tv_iff hb h₀ h₁ hn he hd

end
end Paper.OperationalUniform
