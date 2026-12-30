import Paper.RotationTableCycleWidth
import Paper.EffectTablePolynomial

/-!
# Uniform preprocessing bound including all cyclic matching orders

For fixed depth and precision functions the same polynomial works for
all matching orders and every admissible finite input. The fit and
accuracy assertions concern this same charged execution.
-/

set_option autoImplicit false

namespace Paper.CycleEffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (Code)
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.CycleColumns

variable {B R : ℕ → ℕ → ℕ}

theorem machine_polynomial (d : ℕ) (hd : 4 ≤ d)
    (hb : PolynomialIn B) (hr : PolynomialIn R) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L S : ℕ), 2 ≤ L →
      ∀ (H : Site L → Code) (M : Site L → QubitChannel)
        (U : Gates σ L d) (z : Input σ L d),
        (∀ i, (H i).Valid (M i) (B (L*L) S)) →
        Answers U (R (L*L) S + 10) z →
        (machine (B (L*L) S) (R (L*L) S) H z).2 ≤ C*(L*L+S+1)^k := by
  obtain ⟨C,k,h⟩ := EffectTable.budget_polynomial d hb hr
  exact ⟨C,k,fun _ hσ _ _ hL _ _ _ _ hH hz =>
    (machine_cost hσ hL hd hH hz).trans (h _ _)⟩

/-- A single run computes the rotated gate table and the exact
five-label counts within the common memory and time bounds. -/
theorem machine_complete {σ : ℕ → Fin 4} {L d b r : ℕ} [Nonempty (Site L)] {H : Site L → Code}
    {M : Site L → QubitChannel} {U : Gates σ L d} {z : Input σ L d}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    let y := machine b r H z
    Accurate (fun k => absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
      (fun i => (H i).basis) k * U k) r y.1.1 ∧
    y.1.2 = LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low) ∧
    Fits b r H z ∧ y.2 ≤ EffectTable.budget d b r (L*L) := by
  obtain ⟨_,he,hc⟩ := machine_spec hσ hL hd hH hz
  exact ⟨(machine_accurate hσ hL hd hH hz).1, he, machine_fits hσ hL hd hH hz, hc⟩

end Paper.CycleEffectTable
