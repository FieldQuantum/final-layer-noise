import Paper.OracleInputSample
import Paper.CyclePrecisionConfidence

/-!
# Sampling the ideal marginal after exactly k outcomes are erased

The loss set and exact Haar circuit are the two random objects in the
tail guarantee. The inner program is a conditional seed-count law. Its
gate replies may depend on the loss set and need only satisfy the
advertised accuracy and encoding lengths.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.FixedCount
open Paper.CycleCircuit (standard Index)
open Paper.CyclePrecision (confidenceRequest Ensemble Available KeptTape keptCharge
  keptError increased failure)
open Paper.SpecialUnitary (embed productHaar)

/-- Corollary S1 including the preprocessing and binary retained sweep.
A gate service costing at most T(n+p+1)^j per requested component is
charged separately for every occurrence and component. -/
theorem fixed_count :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀,
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ (L k M : ℕ) (ε : ℝ), 1 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 →
      1 ≤ ε * M → Z * log (2/ε) ≤ k →
      let n := L*L
      let M' := increased n k M
      let A := allowance d T j n M'
      let Ω := Ensemble standard L d
      let μ := productHaar (Index standard L d)
      (∀ (X : Ω) (z : CyclePrecision.Raw standard L d), Available (embed X) A M' z →
        ∀ (R : Finset (Site L)) (seed : KeptTape R M'),
          keptCharge A K M' z R seed ≤ B*(n+M+1)^q) ∧
      ∀ z : Finset (Site L) → Ω → CyclePrecision.Raw standard L d,
        (∀ S, S.card = k → Measurable (z S)) →
        (∀ S, S.card = k → ∀ X, Available (embed X) A M' (z S X)) →
        let F := fun S X => keptError A K M' S X (z S X)
        (∀ S, S.card = k → Integrable (F S) μ) ∧
        uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε := by
  obtain ⟨d₀,hd₀,H⟩ := FullBand.scale
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  obtain ⟨K,hk,hK⟩ := width_constant h.pos C
  obtain ⟨Z,hZ,hz⟩ := LossCount.absorb_factor h.pos h.large
  refine ⟨K,Z,hk,hZ,fun T j => ?_⟩
  obtain ⟨B,q,ht⟩ := CyclePrecision.increased_time d K T j
  refine ⟨B,q,?_⟩
  intro L k M ε hL hsize hε hε' hM hr n M' A Ω μ
  exact ⟨fun X z => ht standard L k M (embed X) z,
    fun _ => CyclePrecision.fixedError_mean (standard_scale h) hK hL hsize hε hM
      (hz n k ε hε hε' hr)⟩

/-- Main-text fixed-mask corollary with a fully integer inverse accuracy
and a bound polynomial in n alone. Failure means that *some* legal
finite transcript makes the conditional TV error at least n^(-a). The
bad set is measurable even though no selector is fixed in advance. -/
theorem high_probability :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ a b : ℝ, 0 < a → 0 < b →
      ∃ (K : ℕ) (D : ℝ), 0 < K ∧ 0 < D ∧
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L k : ℕ), 2 ≤ L*L → k ≤ L*L →
      D * log ↑(L*L) ≤ k →
      let n := L*L
      let M := confidenceRequest n k ⌈a+b⌉₊
      let A := allowance d T j n M
      let μ := productHaar (Index standard L d)
      let bad := fun S => failure standard L d K M S ((n:ℝ)^(-a))
      (∀ (X : Ensemble standard L d) (z : CyclePrecision.Raw standard L d),
        Available (embed X) A M z →
        ∀ (S : Finset (Site L)) (seed : KeptTape (univ \ S) M),
          keptCharge A K M z (univ \ S) seed ≤ B*(n+1)^q) ∧
      (∀ S, MeasurableSet (bad S)) ∧
      uniformMean k (fun S => μ.real (bad S)) ≤ (n:ℝ)^(-b) := by
  obtain ⟨d₀,hd₀,H⟩ := FullBand.scale
  refine ⟨d₀,hd₀,fun d hd a b ha hb => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  obtain ⟨K,hk,hK⟩ := width_constant h.pos C
  obtain ⟨D,hD,hp⟩ := CyclePrecision.confidence_of_scale (standard_scale h) hK ha hb
  refine ⟨K,D,hk,hD,fun T j => ?_⟩
  obtain ⟨B,q,ht⟩ := CyclePrecision.confidence_time d K T j ⌈a+b⌉₊
  refine ⟨B,q,?_⟩
  intro L k hn hsize hr n M A μ bad
  exact ⟨fun X z hz S => ht standard L k (embed X) z hz (univ \ S),
    fun S => CyclePrecision.failure_measurable _ _ _ _ _ S _, hp L k hn hsize hr⟩

end Paper.OracleInput
