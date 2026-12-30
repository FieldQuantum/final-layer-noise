import Paper.TensorCostLabels

/-!
# Bit cost and semantics of the retained and full samplers

The bounds are simultaneous in the seed, mask and history. The table loading
variant includes scheduling and assembly, but assumes that the finite input
words have already been supplied. Its operation count therefore excludes
the internal computation by the input oracle.
-/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.FinitePrecision Paper.ReadoutSeeds Paper.OracleInput

variable {L d r b w g u : ℕ} {U : Gates L d} {ls : Table L}

/-- No real-valued parameter participates in the computation. -/
def bitFromInput (r : ℕ) (z : Input L d) (w g u : ℕ) (seed : Seed L b) :
    (Site L → Bool) × ℕ :=
  let prep := stage z
  let W := digitsIn L d r b
  let y := bitMachine W prep.1 w g u seed
  (y.1, prep.2 * opCost W + y.2)

theorem bitFromInput_refines {z : Input L d} (h : Answers U r z) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    Refines (digitsIn L d r b) (bitFromInput r z w g u seed) (fromInput z w g u seed) := by
  have hs := bitMachine_refines (table_bounds (stage_accurate h)) hw hg hu seed
  simp only [bitFromInput, fromInput, Refines, Nat.add_mul]
  exact ⟨hs.1,Nat.add_le_add_left hs.2 _⟩

theorem Refines.sample_bound {α : Type*} {x y : α × ℕ}
    (h : Refines (digitsIn L d r b) x y) (hc : y.2 ≤ wordBudget L d w) :
    x.2 ≤ sampleBudget (stripDim L d w) L d r b :=
  h.2.trans ((Nat.mul_le_mul hc (opCost_mono (digits_lt_width _ _ _ _).le)).trans
    (sampleBudget_bound L d w r b))

/-- The same budget applies for any externally specified retained set.
In particular this is the subroutine used after drawing the S7 labels. -/
theorem retained_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (hw : w ≤ L)
    (seed : ↥T → Fin (2^b)) :
    let z := bitRetain (digitsIn L d r b) ls T w b seed
    z.1 = LabelWords.runTable ls w b T seed ∧
      z.2 ≤ sampleBudget (stripDim L d w) L d r b := by
  have hh := bitRetain_refines (table_bounds h) T hw seed
  exact ⟨hh.1.trans (retain_eq h T w b seed), hh.sample_bound (retain_cost h T w b seed)⟩

theorem sample_cost (h : Accurate U r ls) (w : ℕ) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    let z := bitMachine (digitsIn L d r b) ls w g u seed
    z.1 = simulate ls w g u seed ∧ z.2 ≤ sampleBudget (stripDim L d w) L d r b := by
  have hh := bitMachine_refines (table_bounds h) hw hg hu seed
  exact ⟨hh.1.trans (machine_eq h w g u seed), hh.sample_bound (machine_cost h w g u seed)⟩

theorem from_input_cost {z : Input L d} (h : Answers U r z) (w : ℕ) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    (bitFromInput r z w g u seed).1 = simulate (build z) w g u seed ∧
    (bitFromInput r z w g u seed).2 ≤ sampleBudget (stripDim L d w) L d r b := by
  have hh := bitFromInput_refines h hw hg hu seed
  exact ⟨hh.1.trans (fromInput_eq h w g u seed), hh.sample_bound (fromInput_cost h w g u seed)⟩

theorem sample_law (h : Accurate U r ls) (w : ℕ) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    LabelWords.empirical (fun seed : Seed L b => (bitMachine (digitsIn L d r b) ls w g u seed).1) =
      OracleInput.law ls w b g u := by
  simp only [(sample_cost h w hw hg hu _).1]
  rfl

theorem retained_law (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (hw : w ≤ L) (b : ℕ) :
    LabelWords.empirical (fun seed : ↥T → Fin (2^b) =>
      (bitRetain (digitsIn L d r b) ls T w b seed).1) = (OracleInput.rule ls b).law T w := by
  simp only [(retained_cost h T w hw _).1]
  exact LabelWords.runTable_law ls w b T

theorem from_input_law {z : Input L d} (h : Answers U r z) (w : ℕ) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    LabelWords.empirical (fun seed : Seed L b => (bitFromInput r z w g u seed).1) =
      OracleInput.law (build z) w b g u := by
  simp only [(from_input_cost h w hw hg hu _).1]
  rfl

end Paper.TensorCost
