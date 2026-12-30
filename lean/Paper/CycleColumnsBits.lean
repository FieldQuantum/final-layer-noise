import Paper.CycleColumns
import Paper.TensorCostColumn

/-!
# Word sizes and bit charges for arbitrary ordered matchings

All possible calls to the sampler use one fixed precision and scratch width,
including calls on records that have zero conditional probability. The bit
charges refer to the indexed word model of TensorCost. The cost to provide
the requested gate answers is separate.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.ReadoutSeeds Paper.CycleCircuit
open Paper.CyclePrecision Paper.TensorCost
open Paper.OracleInput (cone machine retain)
open Paper.TensorChain (event chargedKernel WordsBounded)

variable {σ : ℕ → Fin 4} {L d r b w : ℕ}
variable {U : Gates σ L d} {ls : Table L} {z : Input σ L d}

theorem bounded_cone (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    WordsBounded (cone ls A i).get r :=
  fun t g hg => cone_code_size h A i g (List.mem_flatten.mpr ⟨_, List.get_mem _ t, hg⟩)

theorem physical_event_fits (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) (hw : w ≤ L) :
    let A := context T w i
    let tab := cone ls A i
    EventFits tab.get A w i x s r b := by
  intro A tab
  refine event_fits _ _ _ _ _ _ _ hw (bounded_cone h A i) ?_
  rw [List.ofFn_get, cone_length h]
  exact cone_count h A i

theorem event_transfer (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    let A := context T w i
    let tab := cone ls A i
    TransferFits (chargedKernel tab.get A w i x s) L (eventBits L d r) := by
  intro A tab
  have hd : tab.length = d := cone_length h A i
  rw [← hd]
  refine selected_transfer _ _ _ _ _ _ (bounded_cone h A i) ?_
  rw [List.ofFn_get, hd]
  exact cone_count h A i

theorem event_size (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    (event ls T w i x s).1 ≤ 2^(eventBits L d r) :=
  (le_max_left _ _).trans (event_transfer h T w i x s).result

theorem normalization_size (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (word : Fin (2^b)) :
    TossFits b (event ls T w i x false).1 (event ls T w i x true).1 word
      (eventBits L d r + b + 2) :=
  toss_size word (event_size h T w i x false) (event_size h T w i x true)

/-- Storage for the table and vectors and every possible query. -/
structure SamplerFits (ls : Table L) (d r w b g u : ℕ) : Prop where
  record : ls.flatten.length ≤ d*(L*L)
  table : ∀ k ∈ ls.flatten, ∀ a c, mag (asGI (k.2.2 a c)) < 2^digitsIn L d r b
  storage : cells (stripDim L d w) L d + 64*wordBudget L d w < 2^digitsIn L d r b
  seed : g < 2^digitsIn L d r b ∧ u < 2^digitsIn L d r b ∧ 2^b < 2^digitsIn L d r b
  events : ∀ T i x s,
    let A := context T w i
    let tab := cone ls A i
    EventFits tab.get A w i x s r b
  comparisons : ∀ T i x (word : Fin (2^b)),
    TossFits b (event ls T w i x false).1 (event ls T w i x true).1 word
      (eventBits L d r + b + 2)
  scratch : 2*digitsIn L d r b + 5 < width L d r b

theorem sampler_fits (h : Accurate U r ls) (hw : w ≤ L) {g u : ℕ}
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) : SamplerFits ls d r w b g u := by
  have hbits := magnitude_room L d r b
  have hc := coefficient_room L d r b
  have hb : 2^b < 2^digitsIn L d r b := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨table_count h, ?_, cells_bits _ _ _ _ _, ⟨hg.trans_lt hb, hu.trans_lt hb, hb⟩,
    fun T i x s => physical_event_fits h T w i x s b hw,
    fun T i x word => normalization_size h T w i x word, digits_margin _ _ _ _⟩
  intro k hk a c
  exact (table_code_size h k hk a c).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem query_bit_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    (event ls T w i x s).2 * opCost (width L d r b) ≤
      queryBudgetBits (stripDim L d w) L d r b :=
  (Nat.mul_le_mul_right _ ((event_cost h T w i x s).trans
    (TensorChain.queryBudget_mono (dim_le_stripDim w d i) _ _))).trans
      (queryBudgetBits_bound _ _ _ _ _)

theorem retain_bit_cost (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) :
    (retain ls T w b seed).2 * opCost (width L d r b) ≤
      sampleBudget (stripDim L d w) L d r b :=
  (Nat.mul_le_mul_right _ (retain_cost h T w b seed)).trans (sampleBudget_bound _ _ _ _ _)

theorem machine_bit_cost (h : Accurate U r ls) (w g u : ℕ) (seed : Seed L b) :
    (machine ls w g u seed).2 * opCost (width L d r b) ≤
      sampleBudget (stripDim L d w) L d r b :=
  (Nat.mul_le_mul_right _ (machine_cost h w g u seed)).trans (sampleBudget_bound _ _ _ _ _)

theorem fromInput_bit_cost (h : Answers U r z) (w g u : ℕ) (seed : Seed L b) :
    (fromInput z w g u seed).2 * opCost (width L d r b) ≤
      sampleBudget (stripDim L d w) L d r b :=
  (Nat.mul_le_mul_right _ (fromInput_cost h w g u seed)).trans (sampleBudget_bound _ _ _ _ _)

/-- All bit-length and work bounds apply to the same execution, using the
schedule supplied with the oracle answers. -/
theorem fromInput_fits (h : Answers U r z) (hw : w ≤ L) {g u : ℕ}
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    SamplerFits (stage z).1 d r w b g u ∧
    (fromInput z w g u seed).1 = simulate (build z) w g u seed ∧
    (fromInput z w g u seed).2 * opCost (width L d r b) ≤
      sampleBudget (stripDim L d w) L d r b :=
  ⟨sampler_fits (stage_accurate h) hw hg hu, fromInput_eq h w g u seed,
    fromInput_bit_cost h w g u seed⟩

end Paper.CycleColumns
