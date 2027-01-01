import Paper.ReviewTensorPartials
import Paper.ReviewTensorBudget
import Paper.ReviewTensorWidth

/-!
# From raw signed gate replies to a counted, accurate sampler

The same assembled table gives the physical partial-product expansion,
a common denominator, the single event accuracy, and the finite retained
output law. Gate replies may be noncanonical and need not be unitary.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.CycleColumns
open Paper.Sampler Paper.TensorCost
open Paper.OracleInput (bits gateBits cone)
open Paper.ReadoutSeeds (context)
variable {σ : ℕ → Fin 4} {L d A M w : ℕ} {ε : ℝ}
    {U : Gates σ L d} {z : Raw σ L d}

theorem raw_event (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (ha : Available U A M z) (T : Finset (Site L)) (hw : w ≤ L)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    let r := gateBits L d M
    let b := bits (L*L) M
    let ls := (stage (CyclePrecision.wire A M z)).1
    let B := context T w i
    let tab := cone ls B i
    let y := bitEvent (digitsIn L d r b) ls T w i x s
    tab.length = d ∧ Partials tab.get r B w i x s ∧
    TensorChain.Dyadic.Common tab.get r B w i x s ∧
    ‖(exactEvent U T w i x s).1 - (y.1:ℂ) / 2^TensorChain.eventExponent ls r T w i‖
      ≤ ε / (8 * ↑(L*L) * 2^(L*L)) ∧
    y.2 ≤ queryBudgetBits (stripDim L d w) L d r b := by
  intro r b ls B tab y
  have h := stage_accurate ha.answers
  have hl : tab.length = d := cone_length h _ _
  refine ⟨hl, ?_, common_denominator h T w i x s, event_grid hL hε hM h T hw i x s,
    (binary_query h T hw i x s b).2⟩
  apply partials
  rw [List.ofFn_get, hl]
  exact cone_count h B i

theorem raw_retained (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (ha : Available U A M z) (T : Finset (Site L)) (hw : w ≤ L) :
    tv (marginalDist (born σ L d U) T) (ArticleWindow.before A M w z T) ≤
      tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w) + ε/4 + ε/8 := by
  rw [ArticleWindow.before_eq ha hw T]
  exact retained_budget hL hε hM (stage_accurate ha.answers) T w

end
end Paper.ReviewTensor
