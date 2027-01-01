import Paper.CycleColumnsBinary
import Paper.TensorCostLabels

/-!
# Arbitrary-order implementation of the five-label sampler

The mask and overwrite law is independent of the matching order. In
particular, the same polynomial accounts for the cost of entry requests,
cache assembly and two-word sampling. Generating the replies and the
five counts per site is separate from this evaluation.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.LabelWords Paper.TensorCost
open Paper.ReadoutSeeds (Table Seed)
open Paper.OracleInput (stageBudget maskCost gateBits bits rows)

variable {σ : ℕ → Fin 4} {L d r b w : ℕ} {U : Gates σ L d} {ls : Table L}
  {z : Input σ L d}

theorem label_machine_eq (h : Accurate U r ls) (w : ℕ) (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (machine d r ls w counts seed).1 = simulate ls w counts seed := by
  simp only [machine, marked_eq, retain_eq h]
  rw [stored_eq counts htot]
  rfl

theorem label_machine_law (h : Accurate U r ls) (w : ℕ) (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) :
    empirical (fun seed : Seed L b => (machine d r ls w counts seed).1) =
      law counts (runTable ls w b) := by
  simp only [label_machine_eq h w counts htot]
  rfl

theorem stage_retain_cost (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) :
    stageBudget L d + (OracleInput.retain ls T w b seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (OracleInput.budget_le _ _ _)
  exact Nat.add_le_add_left (Nat.add_le_add (sweep_spec h T w seed le_rfl).2
    (Nat.mul_le_mul_left 64 (Nat.le_self_pow (by decide) _))) _

/-- The common budget covers both table assembly and the label machine. -/
theorem label_machine_cost (h : Accurate U r ls) (w : ℕ) (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    stageBudget L d * opCost (width L d r b) + (machine d r ls w counts seed).2 ≤
      budget (stripDim L d w) L d r b := by
  simp only [machine, ← Nat.add_assoc]
  rw [← Nat.add_mul]
  unfold budget overhead
  rw [← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right ((Nat.mul_le_mul_right _
    (stage_retain_cost h _ _ _ _)).trans (sampleBudget_bound L d w r b)) _)
    (stored_cost counts htot seed.1)

def labelCostAt (d K n M : ℕ) : ℕ :=
  costAt d K n M + overhead n d (precisionAt d n M) (bits n M)

theorem labelCost_polynomial (d K : ℕ) : PolynomialIn (labelCostAt d K) := by
  open PolynomialIn in
  exact (cost_polynomial d K).add
    ((((const 64).mul (((sites.mul sites).add (const 1)).pow 2)).mul
      ((const 16384).mul
        (((wordWidth d (precision_polynomial d) bitLength).add (const 1)).pow 2))).add
      ((sites.mul sites).mul ((const 512).mul (bitLength.add (const 2)))))

theorem labelCostAt_bound (L d K M : ℕ) :
    budget (stripDim L d (rows L K M)) L d (gateBits L d M) (bits (L*L) M) ≤
      labelCostAt d K (L*L) M := by
  apply Nat.add_le_add (costAt_bound _ _ _ _)
  have hn : L ≤ L*L := by nlinarith
  change overhead L d (precisionAt d (L*L) M) _ ≤ _
  unfold overhead maskCost opCost width
  gcongr

theorem binaryLabels_eq (h : Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (binaryLabels (digitsIn L d r b) ls w counts seed).1 = simulate ls w counts seed :=
  (binaryLabels_refines (table_bounds h) hw counts htot seed).1.trans
    (label_machine_eq h w counts htot seed)

theorem binaryLabels_cost (h : Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    stageBudget L d * opCost (width L d r b) +
      (binaryLabels (digitsIn L d r b) ls w counts seed).2 ≤
        budget (stripDim L d w) L d r b :=
  (Nat.add_le_add_left (binaryLabels_refines (table_bounds h) hw counts htot seed).2 _).trans
    (label_machine_cost h w counts htot seed)

theorem binaryLabels_law (h : Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) :
    empirical (fun seed : Seed L b => (binaryLabels (digitsIn L d r b) ls w counts seed).1) =
      law counts (runTable ls w b) := by
  simp only [binaryLabels_eq h hw counts htot]
  rfl

def labelsFromInput (r : ℕ) (z : Input σ L d) (w : ℕ) (counts : Site L → Label → ℕ)
    (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let p := stage z
  let y := binaryLabels (digitsIn L d r b) p.1 w counts seed
  (y.1, p.2 * opCost (width L d r b) + y.2)

theorem labelsFromInput_eq (h : Answers U r z) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (labelsFromInput r z w counts seed).1 = simulate (build z) w counts seed := by
  simp only [labelsFromInput, stage_eq, binaryLabels_eq (build_accurate h) hw counts htot]

theorem labelsFromInput_law (h : Answers U r z) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) :
    empirical (fun seed : Seed L b => (labelsFromInput r z w counts seed).1) =
      law counts (runTable (build z) w b) := by
  simp only [labelsFromInput_eq h hw counts htot]
  rfl

theorem labelsFromInput_cost (h : Answers U r z) (hw : w ≤ L)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (labelsFromInput r z w counts seed).2 ≤ budget (stripDim L d w) L d r b :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right _ (stage_cost z)) _).trans
    (binaryLabels_cost (stage_accurate h) hw counts htot seed)

theorem labelsFromInput_costAt {M : ℕ} (h : Answers U (gateBits L d M) z) (K : ℕ)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^bits (L*L) M)
    (seed : Seed L (bits (L*L) M)) :
    (labelsFromInput (gateBits L d M) z (rows L K M) counts seed).2 ≤
      labelCostAt d K (L*L) M :=
  (labelsFromInput_cost h (OracleInput.rows_le _ _ _) counts htot seed).trans
    (labelCostAt_bound L d K M)

theorem uniform_label_polynomial (d K : ℕ) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (z : Input σ L d), Answers U (gateBits L d M) z →
      ∀ counts : Site L → Label → ℕ, (∀ i, ∑ t, counts i t = 2^bits (L*L) M) →
      ∀ seed : Seed L (bits (L*L) M),
        let y := labelsFromInput (gateBits L d M) z (rows L K M) counts seed
        y.1 = simulate (build z) (rows L K M) counts seed ∧ y.2 ≤ C*(L*L+M+1)^k := by
  obtain ⟨C, k, h⟩ := labelCost_polynomial d K
  exact ⟨C, k, fun _ _ _ _ _ hz c hc seed =>
    ⟨labelsFromInput_eq hz (OracleInput.rows_le _ _ _) c hc seed,
      (labelsFromInput_costAt hz K c hc seed).trans (h _ _)⟩⟩

end Paper.CycleColumns
