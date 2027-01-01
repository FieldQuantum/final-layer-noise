import Paper.OracleInputSample
import Paper.CyclePrecisionWorst

/-!
# The full sampler with a dyadic entry service

The program Service.draw is independent of the constants in the
service-time hypothesis. The mean of the worst error over possible
dyadic replies is bounded, as is the ordinary mean error for every
measurable choice of replies. The probability mass function in both
bounds is the count of seeds of the same binary program.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.OracleInput Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
variable {σ : ℕ → Fin 4} {d K : ℕ} {Z : ℝ}

/-- Both the sharp loss rate and the main-text rate are admitted. -/
def OracleGuarantee (σ : ℕ → Fin 4) (d K : ℕ) (Z : ℝ) : Prop :=
  ∀ T j : ℕ, ∃ B q : ℕ,
  ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 → Sufficient Z (L*L) γ ε →
    ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
    let M := ⌈1/ε⌉₊
    let μ := productHaar (Index σ L d)
    let W : Ensemble σ L d → ℝ := worst hγ hγ' K M
    let F := fun S (o : Service σ L d) =>
      tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
        (o.distribution K M)
    Fintype.card (Tape L M) = 2 ^ randomBits (L*L) M ∧
    Integrable W μ ∧ (∫ S, W S ∂μ) ≤ ε ∧
    (∀ (S : Ensemble σ L d) (o : Service σ L d),
      o.Model (embed S) γ T j → F S o ≤ W S ∧
      ∀ seed : Tape L M, (o.time K M seed : ℝ) ≤ B*(↑(L*L)+2/ε+1)^q) ∧
    ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ S, (o S).Model (embed S) γ T j) →
      Integrable (fun S => F S (o S)) μ ∧ (∫ S, F S (o S) ∂μ) ≤ ε

theorem Simulation.service (h : Simulation σ d K Z) : OracleGuarantee σ d K Z := by
  intro T j
  obtain ⟨B,q,hcost⟩ := Service.polynomial d K T j
  refine ⟨B,q,?_⟩
  intro L γ ε hL hε hε' hr hγ hγ' M μ W F
  obtain ⟨hM,hM'⟩ := inverse_parameter hε hε'
  have ha := h.accurate L M γ ε hL hε hε' hM hr hγ hγ'
  obtain ⟨hi,he⟩ := ha.worst_mean
  refine ⟨h.seed _ _,hi,he,?_,fun _ ho hs => ha.service_mean ho hs⟩
  intro S o hs
  refine ⟨hs.error_le hγ hγ' K M,?_⟩
  intro seed
  have hb := hcost σ L M (embed S) γ o hγ hγ' hs seed
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at hb'
  apply hb'.trans
  rw [Nat.cast_mul]
  gcongr

end Paper.CyclePrecision

namespace Paper.OracleInput
open Paper.CyclePrecision (OracleGuarantee)
open Paper.CycleCircuit (standard)

/-- An oracle sampler for every sufficiently large fixed depth. The
output error is integrated against exact SU(4) gates. -/
theorem oracle_article :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ (K : ℕ) (Z : ℝ),
      0 < K ∧ 0 < Z ∧ OracleGuarantee standard d K Z := by
  obtain ⟨d₀,h₀,H⟩ := main
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨K,Z,h⟩ := H d hd
  exact ⟨K,Z,h.widthPositive,h.ratePositive,h.service⟩

end Paper.OracleInput
