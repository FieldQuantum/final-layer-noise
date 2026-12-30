import Paper.RotationTableCycle
import Paper.CycleColumnsLabels

/-!
# Integer product-basis sampler on a cyclic matching schedule

The inputs are signed integer responses for the effects and the original
gates, plus exactly two random words per site. The returned cost includes
reading the full seed, even when the chosen mask uses no retained draws.
-/

set_option autoImplicit false
namespace Paper.EffectTableSampler
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (Code)
open Paper.CycleCircuit Paper.CyclePrecision Paper.TensorCost
open Paper.ReadoutSeeds (Seed)
open Paper.DepthGeometry (Cyclic)

variable {σ : ℕ → Fin 4} {L d b r w : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates σ L d} {z : Input σ L d}

/-- All arithmetic from the integer answers to the output bits. The shift
from r+10 input precision to r is internal to the table computation. -/
def sample (r w : ℕ) (H : Site L → Code) (z : Input σ L d) (seed : Seed L b) :
    (Site L → Bool) × ℕ :=
  let p := CycleEffectTable.machine b r H z
  let y := binaryLabels (digitsIn L d r b) p.1.1 w p.1.2 seed
  (y.1,p.2 + y.2 + 2*(L*L)*b)

theorem sample_eq (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) (hw : w ≤ L)
    (seed : Seed L b) :
    (sample r w H z seed).1 =
      LabelWords.simulate (CycleEffectTable.machine b r H z).1.1 w
        (CycleEffectTable.machine b r H z).1.2 seed := by
  obtain ⟨ht,hc⟩ := CycleEffectTable.machine_accurate hσ hL hd hH hz
  exact CycleColumns.binaryLabels_eq ht hw _ hc seed

/-- Pointwise equality with the five-label procedure on the rounded
gate and effect data, including histories of zero exact weight. -/
theorem sample_expanded [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) (hw : w ≤ L)
    (seed : Seed L b) :
    (sample r w H z seed).1 =
      LabelWords.simulate
        (build (CycleEffectTable.prepare r (edges_touching_nonempty hσ hL hd)
          (fun i => (H i).rotation (r+10)) z)) w
        (LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low)) seed := by
  obtain ⟨hg,hc,_⟩ := CycleEffectTable.machine_spec hσ hL hd hH hz
  rw [sample_eq hσ hL hd hH hz hw,hg,hc]

theorem sample_cost (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) (hw : w ≤ L)
    (seed : Seed L b) :
    (sample r w H z seed).2 ≤ EffectTable.budget d b r (L*L) +
      LabelWords.budget (stripDim L d w) L d r b + 2*(L*L)*b := by
  obtain ⟨ht,hc⟩ := CycleEffectTable.machine_accurate hσ hL hd hH hz
  have hp := CycleEffectTable.machine_cost hσ hL hd hH hz
  have hy := CycleColumns.binaryLabels_cost ht hw _ hc seed
  exact Nat.add_le_add_right (Nat.add_le_add hp ((Nat.le_add_left _ _).trans hy)) _

end Paper.EffectTableSampler
