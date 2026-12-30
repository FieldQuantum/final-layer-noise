import Paper.CycleColumnsRounding
import Paper.TensorChainRepresentation

/-!
# A physical event with all partial representations and the binary counter

One oracle contract controls gate sizes, the selected geometry, all
complex partial products and sums, and the implemented numerator. This
is the event after selection. The two outcomes can use the same selected
cone. Selection and normalization are included in the sampler bound.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.CyclePrecision Paper.TensorChain Paper.TensorCost
open Paper.ReadoutSeeds (Table queries context context_eq)
open Paper.OracleInput (cone cone_flatten)
open Paper.GatePrecision (precision)
noncomputable section

variable {σ : ℕ → Fin 4} {L d r m w : ℕ}
  {U : Gates σ L d} {ls : Table L}

theorem common_denominator (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    let A := context T w i
    let tab := cone ls A i
    Dyadic.Common tab.get r A w i x s := by
  intro A tab
  apply Dyadic.common_denominator _ _ _ _ _ _ _ (bounded_cone h _ _)
  rw [List.ofFn_get, show tab.length = d from cone_length h A i]
  exact cone_count h A i

theorem decoded_event (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    let A := context T w i
    let tab := cone ls A i
    (transfer (dim w tab.length i) L (Dyadic.decoded tab.get r A w i x s)).1 =
      (scaledEvent ls r T w i x s : ℂ) := by
  intro A tab
  have hm (t : Fin tab.length) : Matching (tab.get t) :=
    cone_matching h A i _ (tab.get_mem t)
  have hs (t : Fin tab.length) (g : IntegerQuery.WordGate L) (hg : g ∈ tab.get t) :
      inside w tab.length i g.1.1 ∧ inside w tab.length i g.2.1.1 := by
    have he : g ∈ (cone ls (retainedWindow T w i) i).flatten := by
      rw [← context_eq]
      exact List.mem_flatten.mpr ⟨_, tab.get_mem t, hg⟩
    obtain ⟨h₁,h₂⟩ := cone_inside h T w i g he
    rw [show tab.length = d from cone_length h A i]
    exact ⟨inside_of_ball h₁, inside_of_ball h₂⟩
  rw [Dyadic.decoded_joint _ _ _ _ _ _ _ hm (fun t g hg =>
      cone_adj h A i g (List.mem_flatten.mpr ⟨_, tab.get_mem t,hg⟩)) hs,
    List.ofFn_get, event_estimate h]
  unfold tab A
  rw [context_eq, cone_flatten]
  rfl

/-- Exact arithmetic, bounded storage, additive event error, and a binary
counter bound for the same record on any legal sequence of matchings. -/
theorem S2_binary_query (h : Accurate U (precision L d m) ls)
    (T : Finset (Site L)) (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let p := precision L d m
    let A := context T w i
    let tab := cone ls A i
    let z := transfer (dim w tab.length i) L (Dyadic.decoded tab.get p A w i x s)
    let y := bitEvent (digitsIn L d p b) ls T w i x s
    tab.length = d ∧ Dyadic.Common tab.get p A w i x s ∧
    z.1 = (y.1:ℂ) / 2^eventExponent ls p T w i ∧
    ‖(exactEvent U T w i x s).1 - z.1‖ ≤ 1 / 2^m ∧
    y.2 ≤ queryBudgetBits (stripDim L d w) L d p b := by
  dsimp only
  rw [decoded_event h]
  obtain ⟨hy,hc⟩ := binary_query h T hw i x s b
  refine ⟨cone_length h _ _, common_denominator h T w i x s, ?_, scaled_error h T w i x s, hc⟩
  rw [scaledEvent, event_eq h, hy]
  push_cast
  rfl

end
end Paper.CycleColumns
