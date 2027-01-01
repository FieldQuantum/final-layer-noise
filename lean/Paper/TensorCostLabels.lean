import Paper.TensorCostMachine
import Paper.LabelWordsMachine

/-! Bitwise S7 sampler. All five labels use the existing binary chooser and
the retained sweep uses the same binary contraction as the ordinary mask. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.FinitePrecision Paper.LabelWords
open Paper.ReadoutSeeds (Table Seed)

variable {L d r b w : ℕ} {ls : Table L} {U : Gates L d}

def binaryLabels (W : ℕ) (ls : Table L) (w : ℕ) (counts : Site L → Label → ℕ)
    (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let v := stored counts seed.1
  let labels := labelsAt v
  let T := univ \ commonSet labels
  let z := bitRetain W ls T w b (fun i => seed.2 i.val)
  (OracleInput.lookup (marked labels T z.1),
    z.2 + (OracleInput.maskCost L * opCost W + charge v))

theorem binaryLabels_refines (h : TableBounds ls d r) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (_htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    let W := digitsIn L d r b
    (binaryLabels W ls w counts seed).1 = (machine d r ls w counts seed).1 ∧
    (binaryLabels W ls w counts seed).2 ≤ (machine d r ls w counts seed).2 := by
  let T := univ \ commonSet (labelsAt (stored counts seed.1))
  have ht := bitRetain_refines h T hw (fun i => seed.2 i.val)
  have hc := opCost_mono (digits_lt_width L d r b).le
  simp only [binaryLabels, machine]
  exact ⟨congrArg (fun z => OracleInput.lookup (marked _ T z)) ht.1,
    Nat.add_le_add (ht.2.trans (Nat.mul_le_mul_left _ hc))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)⟩

theorem binaryLabels_eq (h : OracleInput.Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (binaryLabels (digitsIn L d r b) ls w counts seed).1 = simulate ls w counts seed :=
  (binaryLabels_refines (table_bounds h) hw counts htot seed).1.trans
    (machine_eq h w counts htot seed)

theorem binaryLabels_cost (h : OracleInput.Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (binaryLabels (digitsIn L d r b) ls w counts seed).2 ≤ budget (stripDim L d w) L d r b :=
  (binaryLabels_refines (table_bounds h) hw counts htot seed).2.trans
    (machine_cost h w counts htot seed)

theorem binaryLabels_law (h : OracleInput.Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) :
    empirical (fun seed : Seed L b => (binaryLabels (digitsIn L d r b) ls w counts seed).1) =
      law counts (runTable ls w b) := by
  simp only [binaryLabels_eq h hw counts htot]
  rfl

end Paper.TensorCost
