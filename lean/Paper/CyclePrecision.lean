import Paper.CycleCircuitLightCone
import Paper.OracleInputSelect
import Paper.TensorCostMatching

/-!
# Arbitrary matching schedules and finite gate replies

All geometric, matching and magnitude facts used by the integer column
evaluator hold for any schedule of the four matchings. Cyclicity enters only
the statistical estimates. The cached input and every query use the given
order, including repetitions of one matching at different times.
-/

set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.IntegerQuery Paper.ReadoutSeeds Paper.CycleCircuit
open Paper.OracleInput Paper.TensorCost

variable {σ : ℕ → Fin 4} {L d r : ℕ}

abbrev Input (σ : ℕ → Fin 4) (L d : ℕ) := Index σ L d → Code

def Answers (U : Gates σ L d) (r : ℕ) (z : Input σ L d) : Prop :=
  ∀ k, Close r (U k) (z k)

def Accurate (U : Gates σ L d) (r : ℕ) (ls : Table L) : Prop :=
  List.Forall₂ (List.Forall₂ (AtGate r)) ls (layers σ L d U)

noncomputable def gatesOn (U : Gates σ L d) (A : Finset (Site L)) (i : Site L) : Layer L :=
  (backwardCone (insert i A) (layers σ L d U)).flatten

theorem gate_count (σ : ℕ → Fin 4) (L d : ℕ) : (edges σ L d).length ≤ d * (L * L) := by
  have hm (r : Fin 4) : (matchingEdges L r).length ≤ L * L := by
    rw [← List.toFinset_card_of_nodup (Paper.CircuitDisintegration.matchingEdges_nodup L r),
        ← show (univ : Finset (Site L)).card = L * L by simp [Site]]
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro a ha b hb he
    by_contra hab
    exact (matchingEdges_disjoint (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab).1 he
  suffices ∀ ts : List ℕ, (ts.flatMap fun t =>
      matchingEdges L (σ t)).length ≤ ts.length * (L * L) by
    simpa only [List.length_range] using this (List.range d)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (hm _)


variable {U : Gates σ L d} {ls : Table L}

theorem table_edges (h : Accurate U r ls) :
    ls.map (List.map fun g => (g.1, g.2.1)) =
      (layers σ L d U).map (List.map fun g => (g.1, g.2.1)) :=
  edges_of_related h

theorem table_length (h : Accurate U r ls) : ls.length = d :=
  (List.Forall₂.length_eq h).trans (layers_length σ L d U)

theorem table_count (h : Accurate U r ls) : ls.flatten.length ≤ d * (L * L) := by
  have he := (List.rel_flatten h).length_eq
  rw [layers_flatten, zipGates, List.length_map, List.length_finRange] at he
  exact he.le.trans (gate_count σ L d)

theorem cone_related (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    List.Forall₂ (List.Forall₂ (AtGate r)) (cone ls A i)
      (backwardCone (insert i A) (layers σ L d U)) :=
  List.rel_reverse (select_related (List.rel_reverse h) (insert i A))

theorem cone_edges (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).map (List.map fun g => (g.1, g.2.1)) =
      (backwardCone (insert i A) (layers σ L d U)).map (List.map fun g => (g.1, g.2.1)) :=
  edges_of_related (cone_related h A i)

theorem query_related (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    List.Forall₂ (AtGate r) (queries ls A i) (gatesOn U A i) :=
  List.rel_flatten (cone_related h A i)

theorem cone_length (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).length = d := by
  have aux (t : Table L) (B : Finset (Site L)) : (select B t).length = t.length := by
    induction t generalizing B with
    | nil => rfl
    | cons l t ih => simp only [select, List.length_cons, ih]
  simp only [OracleInput.cone, List.length_reverse, aux, table_length h]

theorem cone_count (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).flatten.length ≤ d * (L * L) := by
  rw [cone_flatten, (query_related h A i).length_eq]
  have hs := (cone_sublist (layers σ L d U) (insert i A)).length_le
  rw [layers_flatten, zipGates, List.length_map, List.length_finRange] at hs
  exact hs.trans (gate_count σ L d)

theorem table_code_size (h : Accurate U r ls) :
    ∀ g ∈ ls.flatten, ∀ a b, max (g.2.2 a b).1.natAbs (g.2.2 a b).2.natAbs ≤ 2^(r+2) := by
  intro g hg
  obtain ⟨_, _, he⟩ := get_exact (List.rel_flatten h) hg
  exact he.2.2.size

theorem cone_code_size (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    ∀ g ∈ (cone ls A i).flatten, ∀ a b,
      max (g.2.2 a b).1.natAbs (g.2.2 a b).2.natAbs ≤ 2^(r+2) := by
  intro g hg
  obtain ⟨_, _, he⟩ := get_exact (query_related h A i) hg
  exact he.2.2.size

theorem cone_adj (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    ∀ g ∈ (cone ls A i).flatten, gridDist g.1 g.2.1 ≤ 1 := by
  intro g hg
  obtain ⟨e, he, hz⟩ := get_exact (query_related h A i) hg
  have hm := (cone_sublist (layers σ L d U) (insert i A)).subset he
  obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp hm
  rw [hz.1, hz.2.1, ((layers_valid σ L d U l hl).1 e he').2]

private theorem endpoints (ls : List (Layer L)) (h : ∀ l ∈ ls, ValidLayer l)
    (A : Finset (Site L)) :
    ∀ g ∈ (backwardCone A ls).flatten, g.1 ∈ ball A ls.length ∧ g.2.1 ∈ ball A ls.length := by
  induction ls using List.reverseRecOn generalizing A with
  | nil => simp [backwardCone_nil]
  | append_singleton prev l ih =>
    intro g hg
    rw [backwardCone_append_singleton] at hg
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_filter, decide_eq_true_eq] at hg
    simp only [List.length_append, List.length_singleton]
    rcases hg with hp | ⟨hl, ha⟩
    · have hb := ih (fun m hm => h m (by simp [hm])) (ball A 1) g hp
      have hsub : ball (ball A 1) prev.length ⊆ ball A (prev.length + 1) := by
        rw [Nat.add_comm]
        exact ball_ball_subset _ _ _
      exact ⟨hsub hb.1, hsub hb.2⟩
    · have hb := edge_in_ball_one (e := (g.1,g.2.1)) ((h l (by simp)).1 g hl).2 ha
      have hsub : ball A 1 ⊆ ball A (prev.length + 1) := ball_mono (by omega)
      exact ⟨hsub hb.1, hsub hb.2⟩

theorem cone_inside (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ g ∈ (cone ls (retainedWindow T w i) i).flatten,
      g.1 ∈ ball (insert i (windowOf w i)) d ∧ g.2.1 ∈ ball (insert i (windowOf w i)) d := by
  intro g hg
  obtain ⟨e, he, hz⟩ := get_exact (query_related h (retainedWindow T w i) i) hg
  rw [hz.1, hz.2.1]
  have hh := endpoints _ (layers_valid σ L d U) (insert i (retainedWindow T w i)) e he
  rw [layers_length] at hh
  have sub : ball (insert i (retainedWindow T w i)) d ⊆ ball (insert i (windowOf w i)) d := by
    intro v hv
    obtain ⟨_, y, hy, hd⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨mem_univ v, y, insert_subset_insert i inter_subset_right hy, hd⟩
  exact ⟨sub hh.1, sub hh.2⟩

theorem table_matching (h : Accurate U r ls) : ∀ l ∈ ls, Matching l := by
  intro l hl
  have hm : l.map (fun g => (g.1, g.2.1)) ∈ ls.map (List.map fun g => (g.1, g.2.1)) :=
    List.mem_map_of_mem hl
  rw [table_edges h, (layers_spec σ L d U).1] at hm
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hm
  exact matching_of_edges ht.symm

theorem cone_matching (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    ∀ l ∈ cone ls A i, Matching l := by
  intro l hl
  rw [OracleInput.cone, List.mem_reverse] at hl
  exact select_matching (ls := ls.reverse)
    (fun l' hl' => table_matching h l' (List.mem_reverse.mp hl')) _ l hl
theorem prepare_cost {U : Gates σ L d} {ls : Table L} (h : Accurate U r ls)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (prepare ls T w i).2 ≤ selectionBudget L d := by
  have hl : ls.reverse.flatten.length = ls.flatten.length := by
    simp only [List.length_flatten, List.map_reverse, List.sum_reverse]
  simp only [prepare, selectionBudget, table_length h]
  apply Nat.add_le_add_right
  apply (selectPass_cost _ _).trans
  rw [hl, List.length_reverse, table_length h]
  gcongr
  exact table_count h

/-- The cache is indexed first by occurrence and then by the row and
column of the four-dimensional matrix. -/
abbrev Cache (σ : ℕ → Fin 4) (L d : ℕ) :=
  _root_.Vector (_root_.Vector (_root_.Vector Pair 4) 4) (edges σ L d).length

def cache (z : Input σ L d) : Cache σ L d :=
  _root_.Vector.ofFn fun k => _root_.Vector.ofFn fun a : Fin 4 =>
    _root_.Vector.ofFn fun b : Fin 4 =>
      z k (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

def fetch (c : Cache σ L d) : Input σ L d := fun k a b =>
  c[k.val][(finProdFinEquiv a).val][(finProdFinEquiv b).val]

theorem fetch_cache (z : Input σ L d) : fetch (cache z) = z := by
  funext k a b
  simp [fetch, cache]

/-- Enumerate the actual matching schedule in order. -/
def layout (σ : ℕ → Fin 4) (L d : ℕ) : List (List (Site L × Site L)) :=
  (List.range d).map fun t => matchingEdges L (σ t)

/-- One cacheable table for all masks, targets, and outcomes. -/
def build (z : Input σ L d) : Table L :=
  attachCodes (layout σ L d) ((List.finRange (edges σ L d).length).map z)

theorem build_accurate {U : Gates σ L d} {z : Input σ L d} (h : Answers U r z) :
    Accurate U r (build z) := by
  unfold Accurate build layout
  rw [← (layers_spec σ L d U).1]
  apply attach_related
  rw [layers_flatten, zipGates, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun k _ => h k

theorem layout_length (σ : ℕ → Fin 4) (L d : ℕ) : (layout σ L d).length = d := by
  simp [layout]

theorem layout_flatten (σ : ℕ → Fin 4) (L d : ℕ) : (layout σ L d).flatten = edges σ L d := by
  simp [layout, edges, List.flatMap_def]

theorem input_count (σ : ℕ → Fin 4) (L d : ℕ) :
    Fintype.card (Fin (edges σ L d).length × EdgeSpace × EdgeSpace) ≤
      16 * d * (L * L) := by
  simp only [Fintype.card_prod, Fintype.card_fin, EdgeSpace, Qubit]
  exact (Nat.mul_le_mul_right _ (gate_count σ L d)).trans (le_of_eq (by ring))

/-- Fill the matrix cache, enumerate all layer addresses and zip the two
streams. The oracle's internal time is charged separately. Each stored
matrix uses 16 complex requests. Two complete generations of the schedule
are paid for, including its use to determine the number of requests. -/
def stage (z : Input σ L d) : Table L × ℕ :=
  let c := cache z
  let p := assemble (layout σ L d) ((List.finRange (edges σ L d).length).map (fetch c))
  (p.1, p.2 + 256 * ((L*L + 1)*(d+1) + (edges σ L d).length))

theorem stage_eq (z : Input σ L d) : (stage z).1 = build z := by
  simp only [stage, fetch_cache, assemble_eq, build]

theorem stage_cost (z : Input σ L d) : (stage z).2 ≤ stageBudget L d := by
  simp only [stage, stageBudget, assemble_cost, layout_flatten, layout_length]
  gcongr <;> exact gate_count σ L d

theorem stage_accurate {U : Gates σ L d} {z : Input σ L d} (h : Answers U r z) :
    Accurate U r (stage z).1 := by rw [stage_eq]; exact build_accurate h


theorem canonical_answers (U : Gates σ L d) (r : ℕ) :
    Answers U r (fun k => encode r (U k)) := fun k => coeff_error r (U k)

end Paper.CyclePrecision
