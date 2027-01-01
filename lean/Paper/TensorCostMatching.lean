import Paper.TensorCostPath
import Paper.OracleInput

/-! The encoded gates in one layer form a genuine matching. This includes
uniqueness of each occurrence, even if two gate matrices are equal. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.IntegerQuery
open Paper.FinitePrecision Paper.ReadoutSeeds Paper.OracleInput

variable {L d r : ℕ} {U : Gates L d} {ls : Table L}

theorem matching_of_edges {l : List (WordGate L)} {k : Fin 4}
    (he : l.map (fun g => (g.1, g.2.1)) = matchingEdges L k) : Matching l := by
  constructor
  · intro g hg
    have h : (g.1, g.2.1) ∈ matchingEdges L k := he ▸ List.mem_map_of_mem hg
    exact (matchingEdges_proper h).1
  · have hp : (matchingEdges L k).Pairwise (fun a b =>
        a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) :=
      (matchingEdges_nodup L k).pairwise_of_forall_ne
        (fun _ ha _ hb => matchingEdges_disjoint ha hb)
    rw [← he, List.pairwise_map] at hp
    exact hp

theorem table_matching (h : Accurate U r ls) : ∀ l ∈ ls, Matching l := by
  intro l hl
  have hm : l.map (fun g => (g.1, g.2.1)) ∈ ls.map (List.map fun g => (g.1, g.2.1)) :=
    List.mem_map_of_mem hl
  rw [table_edges h, circuit_edges] at hm
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hm
  exact matching_of_edges ht.symm

theorem Matching.filter {l : List (WordGate L)} (h : Matching l) (p : WordGate L → Bool) :
    Matching (l.filter p) :=
  ⟨fun g hg => h.1 g (List.mem_filter.mp hg).1, h.2.sublist List.filter_sublist⟩

theorem select_matching (h : ∀ l ∈ ls, Matching l) (A : Finset (Site L)) :
    ∀ l ∈ select A ls, Matching l := by
  induction ls generalizing A with
  | nil => simp [select]
  | cons l ls ih =>
    intro m hm
    rw [select, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact (h l List.mem_cons_self).filter _
    · exact ih (fun l' h' => h l' (List.mem_cons_of_mem _ h')) _ _ hm

theorem cone_matching (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    ∀ l ∈ cone ls A i, Matching l := by
  intro l hl
  rw [OracleInput.cone, List.mem_reverse] at hl
  exact select_matching (ls := ls.reverse)
    (fun l' hl' => table_matching h l' (List.mem_reverse.mp hl')) _ l hl

end Paper.TensorCost
