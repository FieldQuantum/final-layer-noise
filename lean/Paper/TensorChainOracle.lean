import Paper.TensorChainEvent
import Paper.TensorCostHistory
import Paper.TensorCostMatching

/-!
# The counted transfer evaluator agrees with the integer reference query

The proof starts from a concrete layered table, derives all support and
matching hypotheses from the physical circuit, and applies to both signs,
all masks, and arbitrary approximate oracle answers. No positivity of the
conditioning event is assumed.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.FinitePrecision Paper.OracleInput Paper.TensorCost Paper.Sampler

variable {L d r : ℕ}

/-- The entire Gaussian integer is the natural numerator. In particular
the imaginary part vanishes even when the input matrices are nonunitary. -/
theorem transfer_eq_numerator (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (hm : ∀ t, Matching (ls t))
    (hne : ∀ t, ∀ g ∈ ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (chargedTransfer (chargedKernel ls A w i x s) L).1 =
      (numerator (List.ofFn ls).flatten A i x s : GaussianInt) :=
  (transfer_eq_paths ls A w i x s hne hs).trans (paths_eq_numerator ls hm A i x s)

/-- Correctness for selected integer layers with repeats in different layers. -/
theorem selectedEvent_eq (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (hm : ∀ l ∈ tab, Matching l)
    (hne : ∀ g ∈ tab.flatten, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ g ∈ tab.flatten,
      inside w tab.length i g.1.1 ∧ inside w tab.length i g.2.1.1) :
    (selectedEvent tab A w i x s).1 = numerator tab.flatten A i x s := by
  have mem (t : Fin tab.length) (g : WordGate L) (hg : g ∈ tab.get t) :
      g ∈ tab.flatten := List.mem_flatten.mpr ⟨_, tab.get_mem t, hg⟩
  have he := transfer_eq_numerator tab.get A w i x s (fun t => hm _ (tab.get_mem t))
    (fun t g hg => hne _ (mem t g hg)) (fun t g hg => hs _ (mem t g hg))
  simp only [selectedEvent, he, List.ofFn_get, Zsqrtd.natCast_re, Int.natAbs_natCast]

variable {U : Gates L d} {ls : Table L}

/-- All premises of the transfer theorem hold on a physical query. -/
theorem event_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (event ls T w i x s).1 =
      numerator (queries ls (retainedWindow T w i) i) (retainedWindow T w i) i x s := by
  rw [event, context_eq, ← cone_flatten]
  apply selectedEvent_eq _ _ _ _ _ _ (cone_matching h _ _) (cone_adj h _ _)
  intro g hg
  obtain ⟨h₁, h₂⟩ := cone_inside h T w i g hg
  rw [cone_length h]
  exact ⟨inside_of_ball h₁, inside_of_ball h₂⟩

theorem event_context_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (event ls T w i x s).1 =
      numerator (queries ls (context T w i) i) (context T w i) i x s := by
  rw [context_eq]
  exact event_eq h T w i x s

/-- The two signs have the same charge, including impossible conditioning
records and the zero-total fallback in the ticket rule. -/
theorem event_draw (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (b : ℕ) (seed : Fin (2^b)) :
    let z := event ls T w i x
    decide (tickets b (z false).1 (z true).1 ≤ seed.val) =
      draw (queries ls (context T w i) i) (context T w i) i x b seed ∧
    (z false).2 + (z true).2 ≤ 2 * queryBudget (dim w d i) L d := by
  intro z
  constructor
  · unfold z
    rw [event_context_eq h, event_context_eq h]
    rfl
  · rw [two_mul]
    exact Nat.add_le_add (event_cost h T w i x false) (event_cost h T w i x true)

end Paper.TensorChain
