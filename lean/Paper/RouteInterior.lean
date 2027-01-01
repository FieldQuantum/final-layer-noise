import Paper.RouteInteriorPhysical

/-!
# S8. Exponential separation using only the interior progression
-/

set_option autoImplicit false

namespace Paper.RouteInterior
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.SpecialUnitary Paper.SquareFar Paper.SquareFar.Scheduled
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open scoped Paper.SquareFar
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}

open Filter Topology

/-- The factor four permits the floor in the interior count. -/
def rate (d : ℕ) : ℝ := gap d / (4 * (colors d : ℝ))

theorem rate_pos (d : ℕ) : 0 < rate d :=
  div_pos (gap_pos d) (mul_pos (by norm_num) (Nat.cast_pos.mpr (colors_pos d)))

/-- Exact progression first, exponential relaxation second. -/
theorem interior_bound (σ : ℕ → Fin 4) (hL : 2*d+1 ≤ L) (h0 : 0 ≤ γ) (hg : γ ≤ 1/3) :
    1 - Real.exp (-rate d * (L : ℝ)^2) ≤ Scheduled.meanTV σ L d γ := by
  have hc : 0 < (4 : ℝ) * colors d :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (colors_pos d))
  have hs : (L : ℝ)^2 ≤ (4 : ℝ) * colors d * (grid L d).card := by
    exact_mod_cast grid_density hL
  have he : rate d * (L : ℝ)^2 ≤ gap d * (grid L d).card := by
    rw [rate, div_mul_eq_mul_div, div_le_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left hs (gap_pos d).le).trans_eq (by ring)
  have hb := floor_bound σ L d h0 hg
  rw [← grid_card] at hb
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (gap_le_one d))
    (Real.one_sub_le_exp_neg _) (grid L d).card
  have ht := hb.trans hpow
  rw [← Real.exp_nat_mul] at ht
  have hr : ((grid L d).card : ℝ) * -gap d ≤ -rate d * (L : ℝ)^2 := by linarith
  linarith [ht.trans (Real.exp_le_exp.mpr hr)]

theorem interior_circuit (σ : ℕ → Fin 4) (hL : 2*d+1 ≤ L) (h0 : 0 ≤ γ) (hg : γ ≤ 1/3) :
    1 - Real.exp (-rate d * (L : ℝ)^2) ≤
      ∫ U, tv (noisyBorn (depolarizingChannel γ h0 (by linarith))
        (CycleCircuit.state σ L d (embed U))) (uniform (Site L))
          ∂productHaar (CycleCircuit.Index σ L d) := by
  simp_rw [← distance_eq_noisyBorn]
  exact interior_bound σ hL h0 hg

/-- The coefficient and the interior grid are independent of the circuit
schedule. The coefficient is fixed before the noise sequence is chosen. -/
theorem far_uniform (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ g n) → Tendsto g atTop (𝓝 0) →
      ∀ᶠ L : ℕ in atTop, ∀ σ : ℕ → Fin 4,
        1 - Real.exp (-c * (L : ℝ)^2) ≤ Scheduled.meanTV σ L d (g (L^2)) := by
  refine ⟨rate d, rate_pos d, ?_⟩
  intro g hn hg
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (2*d+1), hs.eventually hn,
    hs.eventually (hg.eventually_le_const (show (0 : ℝ) < 1/3 by norm_num))] with L hL h0 hu
  exact fun σ => interior_bound σ hL h0 hu

/-- The schedule can even be chosen separately for every lattice size. -/
theorem meanTV_limit (d : ℕ) (σs : ℕ → ℕ → Fin 4) (g : ℕ → ℝ)
    (hn : ∀ᶠ n in atTop, 0 ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => Scheduled.meanTV (σs L) L d (g (L^2))) atTop (𝓝 1) := by
  obtain ⟨c,hc,hl⟩ := far_uniform d
  have hsq : Tendsto (fun L : ℕ => (L : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun L : ℕ => Real.exp (-c * (L : ℝ)^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hsq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hlow : Tendsto (fun L : ℕ => 1 - Real.exp (-c * (L : ℝ)^2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using he.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    ((hl g hn hg).mono fun L h => h (σs L)) ?_
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hs.eventually hn, hs.eventually (hg.eventually_le_const zero_lt_one)]
    with L h0 h1
  have h := integral_mono (distance_integrable (σs L) L d (g (L^2))) (integrable_const (1 : ℝ))
    (distance_le_one h0 h1)
  simpa [Scheduled.meanTV] using h

end
end Paper.RouteInterior
