import Paper.SquareFarAffinity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# S8, fixed depth on the square lattice (sm:eq:faruniform)

The expectation is over the actual product Haar measure on SU(4) gates.
The finite bound holds for the entire interval 0 ≤ γ ≤ 1/3, all side
lengths and all depths. Fixing the depth gives exponential convergence
of the mean total variation distance to one.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.SpecialUnitary Paper.ChannelsConcrete
open Filter Topology Asymptotics
noncomputable section

/-- The rate in the exponent is independent of L and γ. -/
def decay (d : ℕ) : ℝ := gap d / colors d

theorem decay_pos (d : ℕ) : 0 < decay d :=
  div_pos (gap_pos d) (Nat.cast_pos.mpr (colors_pos d))

theorem log_over_n :
    Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

namespace Scheduled

theorem meanTV_upper (σ : ℕ → Fin 4) (L d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    meanTV σ L d γ ≤ 1 := by
  have h := integral_mono (distance_integrable σ L d γ) (integrable_const (1 : ℝ))
    (distance_le_one h0 h1)
  simpa [meanTV] using h

/-- Finite-size estimate in the noise range used in S8. -/
theorem far_uniform_finite (σ : ℕ → Fin 4) (L d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1/3) :
    1 - Real.exp (-decay d * (L : ℝ)^2) ≤ meanTV σ L d γ := by
  obtain ⟨J,hj,hsize⟩ := exists_separated L d
  have hc : 0 < (colors d : ℝ) := Nat.cast_pos.mpr (colors_pos d)
  have hsize' : (L : ℝ)^2 ≤ (colors d : ℝ) * J.card := by exact_mod_cast hsize
  have he : decay d * (L : ℝ)^2 ≤ gap d * J.card := by
    rw [decay, div_mul_eq_mul_div, div_le_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left hsize' (gap_pos d).le).trans_eq (by ring)
  have hb : 1 - meanTV σ L d γ ≤ Real.exp (-decay d * (L : ℝ)^2) := by
    calc
      _ ≤ (1 - gap d) ^ J.card := mean_overlap σ h0 hγ hj
      _ ≤ Real.exp (-gap d) ^ J.card :=
        pow_le_pow_left₀ (sub_nonneg.mpr (gap_le_one d)) (Real.one_sub_le_exp_neg _) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        linarith
  linarith

/-- The same inequality in terms of the noisy Born law defined by the
concrete Kraus operators, before any classical simplification. -/
theorem far_uniform_circuit (σ : ℕ → Fin 4) (L d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1/3) :
    1 - Real.exp (-decay d * (L : ℝ)^2) ≤
      ∫ U, tv (noisyBorn (depolarizingChannel γ h0 (by linarith))
        (CycleCircuit.state σ L d (embed U))) (uniform (Site L)) ∂productHaar (CycleCircuit.Index σ L d) := by
  simp_rw [← distance_eq_noisyBorn]
  exact far_uniform_finite σ L d h0 hγ

/-- The manuscript's quantifiers, with rates indexed by n = L². -/
theorem far_uniform (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ γ n) →
      Tendsto γ atTop (𝓝 0) →
      ∀ᶠ L : ℕ in atTop, ∀ σ : ℕ → Fin 4, 1 - Real.exp (-c * (L : ℝ)^2) ≤ meanTV σ L d (γ (L^2)) := by
  refine ⟨decay d, decay_pos d, ?_⟩
  intro γ h0 ht
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hs.eventually h0, hs.eventually (ht.eventually_le_const
    (show (0 : ℝ) < 1/3 by norm_num))] with L hl hu
  exact fun σ => far_uniform_finite σ L d hl hu

theorem far_uniform_limit (σ : ℕ → Fin 4) (d : ℕ) (γ : ℕ → ℝ) (h0 : ∀ᶠ n in atTop, 0 ≤ γ n)
    (ht : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => meanTV σ L d (γ (L^2))) atTop (𝓝 1) := by
  obtain ⟨c,hc,h⟩ := far_uniform d
  have hL : Tendsto (fun L : ℕ => (L : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun L : ℕ => Real.exp (-c * (L : ℝ)^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hl : Tendsto (fun L : ℕ => 1 - Real.exp (-c * (L : ℝ)^2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using he.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ((h γ h0 ht).mono fun _ h => h σ) ?_
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hs.eventually h0, hs.eventually (ht.eventually_le_const zero_lt_one)]
    with L hL hU
  exact meanTV_upper σ L d hL hU

/-- In particular this applies to Θ(log n / n) and to smaller noise rates. -/
theorem far_uniform_log (σ : ℕ → Fin 4) (d : ℕ) (γ : ℕ → ℝ) (h0 : ∀ᶠ n in atTop, 0 ≤ γ n)
    (hγ : γ =O[atTop] (fun n : ℕ => Real.log n / (n : ℝ))) :
    Tendsto (fun L : ℕ => meanTV σ L d (γ (L^2))) atTop (𝓝 1) :=
  far_uniform_limit σ d γ h0 (hγ.trans_tendsto log_over_n)

end Scheduled

/-- Standard order specializations. -/
theorem meanTV_upper (L d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    meanTV L d γ ≤ 1 :=
  Scheduled.meanTV_upper CycleCircuit.standard L d h0 h1

theorem far_uniform_finite (L d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1/3) :
    1 - Real.exp (-decay d * (L : ℝ)^2) ≤ meanTV L d γ :=
  Scheduled.far_uniform_finite CycleCircuit.standard L d h0 hγ

theorem far_uniform_circuit (L d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1/3) :
    1 - Real.exp (-decay d * (L : ℝ)^2) ≤
      ∫ U, tv (noisyBorn (depolarizingChannel γ h0 (by linarith))
        (circuitState L d (embed U))) (uniform (Site L)) ∂productHaar (Key L d) :=
  Scheduled.far_uniform_circuit CycleCircuit.standard L d h0 hγ

theorem far_uniform (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ γ n) →
      Tendsto γ atTop (𝓝 0) →
      ∀ᶠ L : ℕ in atTop, 1 - Real.exp (-c * (L : ℝ)^2) ≤ meanTV L d (γ (L^2)) := by
  obtain ⟨c,hc,h⟩ := Scheduled.far_uniform d
  exact ⟨c,hc,fun γ h0 ht => (h γ h0 ht).mono fun _ hh => hh CycleCircuit.standard⟩

theorem far_uniform_limit (d : ℕ) (γ : ℕ → ℝ) (h0 : ∀ᶠ n in atTop, 0 ≤ γ n)
    (ht : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => meanTV L d (γ (L^2))) atTop (𝓝 1) :=
  Scheduled.far_uniform_limit CycleCircuit.standard d γ h0 ht

theorem far_uniform_log (d : ℕ) (γ : ℕ → ℝ) (h0 : ∀ᶠ n in atTop, 0 ≤ γ n)
    (hγ : γ =O[atTop] (fun n : ℕ => Real.log n / (n : ℝ))) :
    Tendsto (fun L : ℕ => meanTV L d (γ (L^2))) atTop (𝓝 1) :=
  Scheduled.far_uniform_log CycleCircuit.standard d γ h0 hγ

end
end Paper.SquareFar
