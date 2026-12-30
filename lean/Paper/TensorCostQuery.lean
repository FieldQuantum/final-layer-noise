import Paper.TensorCostKernel
import Paper.TensorChainOracle

/-! A binary evaluator for one event. The refinement proof needs word and
list bounds only, so it applies to any ordering of the physical matchings.
Its correctness as an event numerator then follows on a physical input. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.TensorChain Paper.ReadoutSeeds Paper.IntegerQuery
open Paper.FinitePrecision Paper.OracleInput

variable {L d r b w : ℕ} {ls : Table L}

structure TableBounds (ls : Table L) (d r : ℕ) : Prop where
  depth : ls.length = d
  count : ls.flatten.length ≤ d*(L*L)
  values : ∀ g ∈ ls.flatten, ∀ a b, mag (asGI (g.2.2 a b)) ≤ 2^(r+2)

theorem table_bounds {U : Gates L d} (h : Accurate U r ls) : TableBounds ls d r :=
  ⟨table_length h, table_count h, table_code_size h⟩

theorem TableBounds.reverse (h : TableBounds ls d r) : TableBounds ls.reverse d r := by
  refine ⟨List.length_reverse.trans h.depth, ?_, ?_⟩
  · simpa only [List.length_flatten, List.map_reverse, List.sum_reverse] using h.count
  · intro g hg
    obtain ⟨l,hl,hg⟩ := List.mem_flatten.mp hg
    exact h.values g (List.mem_flatten.mpr ⟨l,List.mem_reverse.mp hl,hg⟩)

private theorem selected_sublist (ls : Table L) (A : Finset (Site L)) :
    (select A ls).length = ls.length ∧ (select A ls).flatten.Sublist ls.flatten := by
  induction ls generalizing A with
  | nil => exact ⟨rfl, List.Sublist.refl _⟩
  | cons l ls ih =>
    obtain ⟨hlen, hs⟩ := ih (LightCone.ball A 1)
    simp only [select, List.length_cons, hlen, List.flatten_cons]
    exact ⟨trivial, List.filter_sublist.append hs⟩

theorem TableBounds.selected (h : TableBounds ls d r) (A : Finset (Site L)) (i : Site L) :
    TableBounds (cone ls A i) d r := by
  obtain ⟨hlen, hs⟩ := selected_sublist ls.reverse (insert i A)
  exact TableBounds.reverse ⟨hlen.trans h.reverse.depth, hs.length_le.trans h.reverse.count,
    fun g hg => h.reverse.values g (hs.subset hg)⟩

theorem TableBounds.event (h : TableBounds ls d r) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (b : ℕ) (hw : w ≤ L) :
    EventFits ls.get A w i x s r b := by
  refine event_fits _ _ _ _ _ _ _ hw ?_ ?_
  · intro t g hg
    exact h.values g (List.mem_flatten.mpr ⟨ls.get t,ls.get_mem t,hg⟩)
  · rw [List.ofFn_get, h.depth]
    exact h.count

def bitSelected (W : ℕ) (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  let z := bitTransfer W (bitKernel tab.get A w i x s W) L
  (z.1.re.natAbs, z.2 + setupCost (dim w tab.length i) L tab.length tab.flatten.length * opCost W)

theorem bitSelected_refines (h : TableBounds ls d r) (A : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let W := digitsIn L d r b
    Refines W (bitSelected W ls A w i x s) (selectedEvent ls A w i x s) := by
  have hs := h.event A w i x s b hw
  let W := digitsIn L ls.length r b
  have hk : eventBits L ls.length r < W :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs.bound
  have he := bitTransfer_refines (bitKernel ls.get A w i x s W) (chargedKernel ls.get A w i x s)
    (fun j hj a c => bitKernel_refines ls.get A w i x s j a c hs.reader (hs.columns j hj))
    hs.transfer hk
  have he' : digitsIn L d r b = W := by unfold W; rw [h.depth]
  rw [he']
  simp only [Refines, bitSelected, selectedEvent, he.1, Nat.add_mul]
  exact ⟨trivial, Nat.add_le_add_right he.2 _⟩

def bitEvent (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  bitSelected W (cone ls (context T w i) i) (context T w i) w i x s

theorem bitEvent_refines (h : TableBounds ls d r) (T : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let W := digitsIn L d r b
    Refines W (bitEvent W ls T w i x s) (event ls T w i x s) :=
  bitSelected_refines (h.selected _ _) _ hw i x s b

theorem opCost_mono : Monotone opCost := by
  intro a b hab
  unfold opCost
  gcongr

/-- Cost and value of a single contraction on the selected cone. Selection
is charged separately since the two events reuse that cone. -/
theorem query_cost {U : Gates L d} (h : Accurate U r ls) (T : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let A := context T w i
    let z := bitEvent (digitsIn L d r b) ls T w i x s
    z.1 = numerator (queries ls A i) A i x s ∧
      z.2 ≤ queryBudgetBits (stripDim L d w) L d r b := by
  have he := bitEvent_refines (table_bounds h) T hw i x s b
  exact ⟨he.1.trans (event_context_eq h T w i x s), he.2.trans ((Nat.mul_le_mul_left _
    (opCost_mono (digits_lt_width L d r b).le)).trans (event_work_bound h T w i x s b))⟩

end Paper.TensorCost
