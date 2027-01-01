import Paper.TensorCostTransfer
import Paper.TensorCostBudget
import Paper.TensorChainBits
import Paper.TensorCostToss

/-! Sizes of a full event from the dyadic table. The exponents are uniform
over masks, zero probability contexts, seeds and column locations. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.TensorChain Paper.ReadoutSeeds
open Paper.FinitePrecision Paper.OracleInput Paper.IntegerQuery

variable {L d r b : ℕ}

theorem prefix_upper (ls : Layers L d) (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) :
    prefixBits (bondBits L d) (colBits ls r) L + bondBits L d + 1 ≤ eventBits L d r := by
  rw [prefixBits, sum_colBits, eventBits, Nat.succ_mul L (bondBits L d+1)]
  have h := Nat.mul_le_mul_left (2*(r+2)+2) hc
  omega

theorem selected_transfer (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (hm : WordsBounded ls r)
    (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) :
    TransferFits (chargedKernel ls A w i x s) L (eventBits L d r) := by
  refine transfer_sizes (dim_bits w d i) ?_ (prefix_upper ls hc)
  rw [chargedKernel_value]
  exact fun j _ a b => kernel_mag ls A w i x s j a b hm

variable {U : Gates L d} {ls : Table L}

theorem event_transfer (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    let A := context T w i
    let tab := cone ls A i
    TransferFits (chargedKernel tab.get A w i x s) L (eventBits L d r) := by
  intro A tab
  have hlen : tab.length = d := cone_length h A i
  have hc : (List.ofFn tab.get).flatten.length ≤ tab.length*(L*L) := by
    rw [List.ofFn_get, hlen]
    exact cone_count h A i
  have he : eventBits L d r = eventBits L tab.length r := by rw [hlen]
  rw [he]
  exact selected_transfer _ _ _ _ _ _ (wordsBounded_cone h A i) hc

theorem event_size (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (event ls T w i x s).1 ≤ 2^(eventBits L d r) :=
  (le_max_left _ _).trans (event_transfer h T w i x s).result

theorem normalization_size (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (word : Fin (2^b)) :
    TossFits b (event ls T w i x false).1 (event ls T w i x true).1 word
      (eventBits L d r+b+2) :=
  toss_size word (event_size h T w i x false) (event_size h T w i x true)

theorem queryBudget_wordBudget (L d w : ℕ) :
    queryBudget (stripDim L d w) L d ≤ wordBudget L d w := by
  unfold queryBudget wordBudget
  gcongr
  · decide
  · omega
  · decide

theorem event_word_count (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (event ls T w i x s).2 ≤ wordBudget L d w :=
  (event_cost h T w i x s).trans ((queryBudget_mono (dim_le_stripDim w d i) _ _).trans
    (queryBudget_wordBudget L d w))

theorem event_work_bound (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (b : ℕ) :
    (event ls T w i x s).2 * opCost (width L d r b) ≤
      queryBudgetBits (stripDim L d w) L d r b :=
  (Nat.mul_le_mul_right _ ((event_cost h T w i x s).trans
    (queryBudget_mono (dim_le_stripDim w d i) _ _))).trans (queryBudgetBits_bound _ _ _ _ _)

end Paper.TensorCost
