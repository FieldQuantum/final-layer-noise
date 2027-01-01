import Paper.CyclePrecisionResult
import Paper.FullBand

/-!
# Main sampling result for the standard schedule

The program takes binary dyadics and uniform words. Its only
depth-dependent integer parameter is the width coefficient. The
same parameter gives both the mean total-variation guarantee and
the polynomial bit-time bound.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Real MeasureTheory FinalLayer Paper.Circuit Paper.FinitePrecision
open Paper.CycleCircuit (standard)
open Paper.CyclePrecision (Simulation Sufficient)
open Paper.SpecialUnitary (SU4 embed productHaar)
open Paper.ChannelsConcrete

theorem standard_scale {d : ℕ} {C c : ℝ} (h : SharpModel.Scale d C c) :
    GroupAssembly.Scale standard d C c := ⟨h.large,h.pos,h.short⟩

/-- No mixing, truncation, gate-rounding, or sampling estimate is
assumed here. An oracle invocation is charged under the stated bit
access model, as detailed in CyclePrecision.Runtime. -/
theorem main :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∃ (K : ℕ) (Z : ℝ), Simulation standard d K Z := by
  obtain ⟨d₀,h₀,H⟩ := FullBand.scale
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨C,c,h⟩ := H d hd
  exact CyclePrecision.simulation_of_scale (standard_scale h)

/-- A direct expansion with the article's weaker threshold. The same
program appears inside the seed-count law and in the bit budget. The
evaluation time is bounded for every circuit and seed, including all
histories having very small or zero probability. -/
theorem article :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B k : ℕ,
      ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      Z * log (↑(L*L)/ε) / ↑(L*L) ≤ γ →
      ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
      let M := ⌈1/ε⌉₊
      let A := allowance d T j (L*L) M
      let Ω := CyclePrecision.Ensemble standard L d
      let μ := productHaar (CycleCircuit.Index standard L d)
      ∀ (z : Ω → Raw L d) (a : Ω → Dyad),
      Measurable z → Measurable a →
      (∀ S, CyclePrecision.Supplied (σ := standard) (L := L) (d := d)
        (embed S) γ A M (z S) (a S)) →
      let F := fun S => tv
        (noisyBorn (depolarizingChannel γ hγ hγ') (circuitState L d (embed S)))
        (CyclePrecision.programLaw (σ := standard) (L := L) (d := d) A K M (z S) (a S))
      Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
      ∀ (S : Ω) (seed : CyclePrecision.Tape L M),
        (CyclePrecision.bitCharge (σ := standard) (d := d) A K M (z S) (a S) seed : ℝ) ≤
          B*(↑(L*L) + 2/ε + 1)^k := by
  obtain ⟨d₀,h₀,H⟩ := main
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨K,Z,h⟩ := H d hd
  refine ⟨K,Z,h.widthPositive,h.ratePositive,fun T j => ?_⟩
  obtain ⟨B,k,hcost⟩ := h.time T j
  refine ⟨B,k,?_⟩
  intro L γ ε hL hε hε' hr hγ hγ' M A Ω μ z a hz ha hs F
  obtain ⟨hM,hM'⟩ := CyclePrecision.inverse_parameter hε hε'
  have hm := h.accurate L M γ ε hL hε hε' hM (.inr hr) hγ hγ'
  obtain ⟨hf,he⟩ := hm.2.2 A z a hz ha hs
  refine ⟨hf,he,fun S seed => ?_⟩
  have hc := (hcost L M (embed S) γ (z S) (a S) (hs S)).2.2 seed
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  apply hc'.trans
  rw [Nat.cast_mul]
  gcongr

end Paper.OracleInput
