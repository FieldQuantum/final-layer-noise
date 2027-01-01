import Paper.AllToAll

/-! # The logarithmic-depth limit in S8

For any sequence of even sizes tending to infinity, n times the readout
depolarization rate need only diverge. The logarithmic-rate statement uses
any strictly positive lower constant. The expectation is over circuits
with TV evaluated for each separate realization. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Filter Real Paper.Circuit Paper.Sampler
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {γ : ι → ℝ}

theorem mean_noisy_nonneg {N : ℕ} (he : Even N) (D : ℕ) {rate : ℝ}
    (h₀ : 0 ≤ rate) (h₁ : rate ≤ 1) :
    0 ≤ expectation D (noisyError (V := Fin N) h₀ h₁) := by
  have hv : Even (Fintype.card (Fin N)) := by simpa using he
  calc
    0 = expectation D (fun _ : State (Fin N) => 0) := (expectation_const hv D 0).symm
    _ ≤ _ := expectation_mono D continuous_const (continuous_noisyError h₀ h₁)
      (fun _ _ => by unfold noisyError FinalLayer.tv; positivity)

/-- At logarithmic depth any diverging expected number of flags suffices
for convergence in mean total variation. -/
theorem mean_tv_tendsto_zero (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, 200 * log (n i) ≤ (d i : ℝ))
    (hr : Tendsto (fun i => (n i : ℝ) * γ i) l atTop) :
    Tendsto (fun i => expectation (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := min (δ / 2) (1/4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε' : ε < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hlog : Tendsto (fun i => log (n i)) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [he,hd,tendsto_atTop.mp hn 2,
    tendsto_atTop.mp hr (4 * log (1 / ε)),tendsto_atTop.mp hlog (-log ε)] with i hE hD hN hR hL
  have hp : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
  have hdepth : 100 * log (n i / ε) ≤ (d i : ℝ) := by
    rw [log_div hp.ne' hε.ne']
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mean_noisy_nonneg hE (d i) (h₀ i) (h₁ i))]
  exact (((uniform_sampling_log hE hN hε hε' hdepth).2 (γ i) (h₀ i) (h₁ i)).2 hR).trans_lt hεδ

/-- In particular the opening comparison of S8 holds for every positive
constant multiplying log n divided by n, with no upper-rate assumption
except physicality. -/
theorem mean_tv_log_rate (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, 200 * log (n i) ≤ (d i : ℝ))
    {c : ℝ} (hc : 0 < c) (hr : ∀ᶠ i in l, c * log (n i) ≤ (n i : ℝ) * γ i) :
    Tendsto (fun i => expectation (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) := by
  have hlog : Tendsto (fun i => log (n i)) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  exact mean_tv_tendsto_zero h₀ h₁ hn he hd (tendsto_atTop_mono' l hr (hlog.const_mul_atTop hc))

end
end Paper.AllToAll
