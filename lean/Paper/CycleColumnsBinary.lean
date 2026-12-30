import Paper.CycleColumnsPolynomial
import Paper.TensorCostMachine

/-!
# Binary arithmetic for a sampler with a prescribed matching order

This is a worst-case bound on the counter returned by the binary evaluator.
The two counters are compared on the same seed. The cost of generating the
gate answers and the supplied thresholds is separate from this computation.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.ReadoutSeeds Paper.CycleCircuit
open Paper.CyclePrecision Paper.TensorCost
open Paper.IntegerQuery (numerator draw)
open Paper.OracleInput (bits gateBits rows rows_le)

variable {σ : ℕ → Fin 4} {L d r b w g u M : ℕ} {U : Gates σ L d}
  {z : Input σ L d} {ls : Table L}

theorem table_bounds (h : Accurate U r ls) : TableBounds ls d r :=
  ⟨table_length h, table_count h, table_code_size h⟩

private theorem work_le {B : ℕ} {α : Type*} {y y' : α × ℕ}
    (h : Refines (digitsIn L d r b) y y') (hc : y'.2 * opCost (width L d r b) ≤ B) :
    y.2 ≤ B :=
  h.2.trans ((Nat.mul_le_mul_left _ (opCost_mono (digits_lt_width L d r b).le)).trans hc)

/-- Once the cone has been selected, the binary folded transfer gives the
exact integer numerator, for both outcomes and every record. -/
theorem binary_query (h : Accurate U r ls) (T : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let A := context T w i
    let y := bitEvent (digitsIn L d r b) ls T w i x s
    y.1 = numerator (queries ls A i) A i x s ∧
      y.2 ≤ queryBudgetBits (stripDim L d w) L d r b := by
  have he := bitEvent_refines (table_bounds h) T hw i x s b
  exact ⟨he.1.trans (event_eq h T w i x s), work_le he (query_bit_cost h T w i x s b)⟩

theorem binary_draw (h : Accurate U r ls) (T : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (seed : Fin (2^b)) :
    let A := context T w i
    let y := bitTarget (digitsIn L d r b) ls T w i x seed
    y.1 = draw (queries ls A i) A i x b seed ∧
      y.2 ≤ OracleInput.targetBudget L d w * opCost (width L d r b) := by
  have he := bitTarget_refines (table_bounds h) T hw i x seed
  exact ⟨he.1.trans (target_eq h T w i x seed),
    work_le he (Nat.mul_le_mul_right _ (target_cost h T w i x seed))⟩

theorem binary_retain (h : Accurate U r ls) (T : Finset (Site L))
    (hw : w ≤ L) (seed : ↥T → Fin (2^b)) :
    let y := bitRetain (digitsIn L d r b) ls T w b seed
    y.1 = OracleInput.output ls T w b seed ∧
      y.2 ≤ sampleBudget (stripDim L d w) L d r b := by
  have he := bitRetain_refines (table_bounds h) T hw seed
  exact ⟨he.1.trans (retain_eq h T w b seed), work_le he (retain_bit_cost h T w b seed)⟩

theorem binary_retain_law (h : Accurate U r ls) (T : Finset (Site L))
    (hw : w ≤ L) (b : ℕ) (x : ↥T → Bool) :
    ((univ.filter fun seed => (bitRetain (digitsIn L d r b) ls T w b seed).1 = x).card : ℝ) /
      Fintype.card (↥T → Fin (2^b)) = (OracleInput.rule ls b).law T w x := by
  simp only [fun seed : ↥T → Fin (2^b) => (binary_retain h T hw seed).1, OracleInput.output_law]

/-- Read each answer into the cache once and run binary arithmetic.
Storage and schedule operations pay the full RAM price. -/
def bitFromInput (r : ℕ) (z : Input σ L d) (w g u : ℕ) (seed : Seed L b) :
    (Site L → Bool) × ℕ :=
  let W := digitsIn L d r b
  let p := stage z
  let y := bitMachine W p.1 w g u seed
  (y.1, p.2 * opCost W + y.2)

theorem bitFromInput_refines (h : Answers U r z) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    Refines (digitsIn L d r b) (bitFromInput r z w g u seed) (fromInput z w g u seed) := by
  have he := bitMachine_refines (table_bounds (stage_accurate h)) hw hg hu seed
  simp only [Refines, bitFromInput, fromInput, Nat.add_mul]
  exact ⟨he.1, Nat.add_le_add_left he.2 _⟩

theorem bitFromInput_eq (h : Answers U r z) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    (bitFromInput r z w g u seed).1 = simulate (build z) w g u seed :=
  (bitFromInput_refines h hw hg hu seed).1.trans (fromInput_eq h w g u seed)

theorem bitFromInput_law (h : Answers U r z) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (x : Site L → Bool) :
    ((univ.filter fun seed : Seed L b => (bitFromInput r z w g u seed).1 = x).card : ℝ) /
      Fintype.card (Seed L b) = OracleInput.law (build z) w b g u x := by
  simp only [bitFromInput_eq h hw hg hu, OracleInput.law]

theorem bitFromInput_cost (h : Answers U r z) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    (bitFromInput r z w g u seed).2 ≤ sampleBudget (stripDim L d w) L d r b :=
  work_le (bitFromInput_refines h hw hg hu seed) (fromInput_bit_cost h w g u seed)

theorem bitFromInput_costAt (h : Answers U (gateBits L d M) z) (K : ℕ)
    (hg : g ≤ 2^bits (L*L) M) (hu : u ≤ 2^bits (L*L) M) (seed : Seed L (bits (L*L) M)) :
    (bitFromInput (gateBits L d M) z (rows L K M) g u seed).2 ≤ costAt d K (L*L) M :=
  (bitFromInput_cost h (rows_le _ _ _) hg hu seed).trans (costAt_bound L d K M)

/-- Every mask, prefix and seed is covered by the same polynomial.
The gate-answer stream and the two local thresholds are supplied as input. -/
theorem uniform_binary_polynomial (d K : ℕ) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (z : Input σ L d), Answers U (gateBits L d M) z →
      ∀ g u : ℕ, g ≤ 2^bits (L*L) M → u ≤ 2^bits (L*L) M →
      ∀ seed : Seed L (bits (L*L) M),
        SamplerFits (stage z).1 d (gateBits L d M) (rows L K M) (bits (L*L) M) g u ∧
        (bitFromInput (gateBits L d M) z (rows L K M) g u seed).1 =
          simulate (build z) (rows L K M) g u seed ∧
        (bitFromInput (gateBits L d M) z (rows L K M) g u seed).2 ≤ C*(L*L+M+1)^k := by
  obtain ⟨C, k, h⟩ := cost_polynomial d K
  exact ⟨C, k, fun _ _ _ _ _ hz g u hg hu seed =>
    ⟨sampler_fits (stage_accurate hz) (rows_le _ _ _) hg hu,
      bitFromInput_eq hz (rows_le _ _ _) hg hu seed,
      (bitFromInput_costAt hz K hg hu seed).trans (h _ _)⟩⟩

end Paper.CycleColumns
