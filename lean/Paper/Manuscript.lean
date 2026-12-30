import Paper.ReadoutApplications
import Paper.SingleQubit

/-! Error statements on the scale used in the main text. The coefficient in
the hypothesis is chosen before the grid, accuracy, channel and measurement
basis. The implementation uses a smaller internal coefficient. No bit-operation
bound is asserted here. -/
set_option autoImplicit false
namespace Paper.Manuscript
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.AdaptiveWindow
open Paper.FinitePrecision Paper.SpecialUnitary Paper.ObservableMean
noncomputable section

/-- At most a factor three in the rate constant pays for all accuracy splits. -/
theorem log_budget {L : ℕ} {ε t : ℝ} (hL : 2 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 0 < t) (ht' : ε/6 ≤ t) :
    log (↑(L*L) / t) ≤ 3 * log (↑(L*L) / ε) := by
  let n : ℝ := ↑(L*L)
  have hn : 4 ≤ n := by unfold n; exact_mod_cast (show 4 ≤ L*L by nlinarith)
  have hp : 0 < n := by linarith
  have hx : 4 ≤ n / ε := (le_div_iff₀ hε).mpr (by linarith)
  have he : n / t ≤ (n / ε)^3 := by
    calc
      _ ≤ n / (ε/6) := div_le_div_of_nonneg_left hp.le (by positivity) ht'
      _ = n / ε * 6 := by ring
      _ ≤ n / ε * (n / ε)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  have h := log_le_log (div_pos hp ht) he
  rw [log_pow] at h
  norm_num at h
  exact h

/-- Corollary 2, mean TV for a common channel. The result refers to the law of
the full finite seed experiment, including the erasure and filler words. -/
theorem readout :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let w := window L ((K/3) * log (↑n / (ε/2)))
        let b := coinBits n (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (ReadoutSeeds.law N w b (embed A))
        K * log (↑n / ε) ≤ ↑n * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := ReadoutSeeds.channel_bound
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,h⟩ := H d hd
  refine ⟨3*K, by positivity, ?_⟩
  intro L N ε hL hε hε' n w b μ f hr
  have hz : K * log (↑n / (ε/2)) ≤ ↑n * gammaEff N :=
    (mul_le_mul_of_nonneg_left (log_budget hL hε hε' (half_pos hε) (by linarith)) hK.le).trans
      (by rw [← mul_assoc, mul_comm K]; exact hr)
  obtain ⟨hi,he⟩ := h L N ε hL hε hε' hz
  have hw : w = window L (K * log (↑n / (ε/2))) := by
    unfold w
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  unfold f
  rw [hw]
  exact ⟨hi,he.trans (by linarith)⟩

/-- Theorem 1, error for the concrete Kraus model of depolarization. -/
theorem depolarizing :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (γ ε : ℝ), 2 ≤ L → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1), 0 < ε → ε ≤ 1 →
        let n := L * L
        let N := depolarizingChannel γ hγ hγ'
        let w := window L ((K/3) * log (↑n / (ε/2)))
        let b := coinBits n (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (ReadoutSeeds.law N w b (embed A))
        K * log (↑n / ε) ≤ ↑n * γ →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := readout
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,h⟩ := H d hd
  refine ⟨K,hK,?_⟩
  intro L γ ε hL hγ hγ' hε hε' n N w b μ f hr
  exact h L N ε hL hε hε' (by unfold N; rw [(table1_depolarizing hγ hγ').1]; exact hr)

/-- Corollary 3 in the rotated Born and independent fair replacement model.
The function h is the approximation actually used on each sampled string. -/
theorem observable :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ) (f h : (Site L → Bool) → ℝ),
        2 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        (∀ x, |f x| ≤ 1) → (∀ x, |h x - f x| ≤ ε/6) →
        let n := L*L
        let w := window L ((K/3) * log (↑n / (ε/6)))
        let b := coinBits n (ε/6)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A => roundedMAE
          (fill γ (1/2) (marginalDist (bornProb (applyAllSingles V (circuitState L d (embed A))))))
          (ProductBasis.law γ w b (ProductBasis.rotate V (embed A))) f h ⌈36/ε^2⌉₊
        K * log (↑n / ε) ≤ ↑n * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := ReadoutApplications.basis_mean
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,g⟩ := H d hd
  refine ⟨3*K,by positivity,?_⟩
  intro L V γ ε f h hL hγ hγ' hε hε' hf hh n w b μ err hr
  have hz : K * log (↑n / (ε/6)) ≤ ↑n * γ :=
    (mul_le_mul_of_nonneg_left (log_budget hL hε hε' (by positivity : 0 < ε/6) le_rfl)
      hK.le).trans (by rw [← mul_assoc, mul_comm K]; exact hr)
  have he : ε/3/2 = ε/6 := by ring
  have hx := g L V γ (ε/3) f h hL hγ hγ' (by positivity) (by linarith)
    hf (by rw [he]; exact hh)
  have hm : 4 / (ε/3)^2 = 36/ε^2 := by field_simp; ring
  simp only [he, hm, mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at hx
  unfold err w b
  rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  exact hx hz

end
end Paper.Manuscript
