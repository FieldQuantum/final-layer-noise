import Paper.NewSamplerWitness

/-!
# Theorem 2, with fixed tolerance and per-tape cost polynomial in n

The exponent q can be chosen before ε. For fixed ε only the prefactor
in the time estimate and the coefficient of log (1/ε) depend on ε.
The sampler itself receives neither coefficient as input.
-/
set_option autoImplicit false
namespace Paper.NewSampler
open Real Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.NewLogScale (coefficient)
open Paper.SpecialUnitary (embed productHaar)
open Paper.AccuracyInput (Represents first_exists read)
variable {d K B q n : ℕ} {γ ε Z : ℝ}

private theorem fixed_cost (hn : (1 : ℝ) ≤ n) (he : 0 < ε) (B q : ℕ) :
    3 * (40 * (2 / ε + 1) ^ 2 + B * (↑n + 2 / ε + 1) ^ q) ≤
    3 * (40 * (2 / ε + 1) ^ 2 + B * (2 + 2 / ε) ^ q) * (n : ℝ)^q := by
  have hbase : (↑n : ℝ) + 2 / ε + 1 ≤ (2 + 2 / ε) * n := by
    nlinarith only [hn, mul_nonneg (by positivity : (0:ℝ) ≤ 2 / ε) (sub_nonneg.mpr hn)]
  rw [mul_assoc (3:ℝ), add_mul, mul_assoc (B:ℝ), ← mul_pow]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase q) (by positivity)

/-- End-to-end form of arXiv main 237–239 for the binary tolerance
program. The rate is a sufficient hypothesis, not a lower bound on all
possible algorithms. The common constant Z also works in S1. -/
theorem fixed_direct (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ q : ℕ, ∀ ε : ℝ, ∀ he : 0 < ε, ε < 1 →
    ∃ A P : ℝ, 0 < A ∧ 0 < P ∧ A * log (1/ε) = Z * log (2/ε) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
    ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1), A * log (1/ε) / ↑(L*L) ≤ γ →
    ∀ (b : ℕ → Bool) (hb : Represents b ε) (o : Ensemble σ L d → Service σ L d),
    Service.Regular o → (∀ X, (o X).Model (embed X) γ T j) →
    let R := read b (first_exists hb he)
    let M := R.1
    let n := L*L
    let μ := productHaar (Index σ L d)
    let run := fun X (s : Tape L M) => OperationalCost.run (o X) K M none s
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
      (state σ L d (embed X))) (LabelWords.empirical (fun s => (run X s).1))
    request d n M ≤ digitFactor d Z * n ∧
    Fintype.card (Tape L M) = 2 ^ randomBits n M ∧
    randomBits n M ≤ 2 * digitFactor 0 Z * n^2 ∧
    (∀ s, Measurable (fun X => (run X s).1)) ∧
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧
    ∀ X s, (R.2 : ℝ) + ((run X s).2 : ℝ) ≤ P * (n : ℝ)^q := by
  obtain ⟨K,Z,hK,hZ,h⟩ := shared hd
  refine ⟨K,Z,hK,hZ,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := h T j
  refine ⟨q,fun ε he he' => ?_⟩
  obtain ⟨hc,hce,hf⟩ := hp.2.2.1 ε he he'
  refine ⟨coefficient Z ε,3 * (40 * (2 / ε + 1) ^ 2 + B * (2 + 2 / ε) ^ q),
    hc,by positivity,hce,?_⟩
  intro σ hσ L γ hL h₀ h₁ hr b hb o ho hs R M n μ run F
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hnr : (1:ℝ) ≤ ↑n := by exact_mod_cast hn
  have hrt := NewLogScale.sufficient_fixed hZ he he' hn hr
  obtain ⟨hprec,hbits,_⟩ := NewBasic.resources d hZ hn he h₁ hrt hb
  obtain ⟨hcard,hh⟩ := hf hσ L γ hL hr he h₀ h₁ b hb
  obtain ⟨hi,hm,ht⟩ := hh o ho hs
  exact ⟨hprec,hcard,hbits,draw_measurable h₀ h₁ ho hs K M,hi,hm,
    fun X s => (ht X s).trans (fixed_cost hnr he B q)⟩

end Paper.NewSampler
