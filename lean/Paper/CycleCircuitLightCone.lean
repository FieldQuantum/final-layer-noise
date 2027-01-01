import Paper.CycleCircuit
import Paper.CircuitDisintegration

/-!
# Physical matching layers and causal factorization for S11

Segment the actual list of gate occurrences along the matching lengths.
The result has exactly the requested edge order and preserves every gate
entry. Once the list is validated, causal factorization applies even to
a schedule which is not periodic.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.CircuitDisintegration
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} {α β γ : Type}

private def segment : List (List α) → List β → List (List β)
  | [], _ => []
  | l :: ls, gs => gs.take l.length :: segment ls (gs.drop l.length)

private theorem segment_spec (f : β → α) (ls : List (List α)) (gs : List β)
    (h : gs.map f = ls.flatten) :
    (segment ls gs).map (List.map f) = ls ∧ (segment ls gs).flatten = gs := by
  induction ls generalizing gs with
  | nil =>
    have he : gs = [] := by simpa using h
    rw [he]
    exact ⟨rfl, rfl⟩
  | cons l ls ih =>
    rw [List.flatten_cons] at h
    have hh : (gs.take l.length).map f = l := by rw [List.map_take, h]; simp
    have ht : (gs.drop l.length).map f = ls.flatten := by rw [List.map_drop, h]; simp
    obtain ⟨hm, hf⟩ := ih _ ht
    simp only [segment, List.map_cons, hh, hm, List.flatten_cons, hf,
      List.take_append_drop, and_self]

private theorem segment_map (ls : List (List α)) (gs : List β) (f : β → γ) :
    (segment ls gs).map (List.map f) = segment ls (gs.map f) := by
  induction ls generalizing gs with
  | nil => rfl
  | cons l ls ih => simp only [segment, List.map_cons, List.map_take, List.map_drop, ih]

abbrev Occurrence (L : ℕ) := Site L × Site L × Gate EdgeSpace

/-- The list of actual simultaneous matching layers. -/
def layers (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) : List (List (Occurrence L)) :=
  segment ((List.range d).map fun t => matchingEdges L (σ t)) (zipGates (edges σ L d) U)

theorem layers_spec (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    (layers σ L d U).map (List.map fun g => (g.1, g.2.1)) =
      (List.range d).map (fun t => matchingEdges L (σ t)) ∧
    (layers σ L d U).flatten = zipGates (edges σ L d) U := by
  apply segment_spec
  change (zipGates (edges σ L d) U).map (fun g => (g.1, g.2.1)) = edges σ L d
  apply List.ext_getElem
  · simp [zipGates]
  · intro i h1 h2
    simp [zipGates]

theorem layers_length (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    (layers σ L d U).length = d := by
  simpa only [List.length_map, List.length_range] using
    congrArg List.length (layers_spec σ L d U).1

theorem layers_flatten (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    (layers σ L d U).flatten = zipGates (edges σ L d) U :=
  (layers_spec σ L d U).2

theorem layer_edges {U : Gates σ L d} {l : List (Occurrence L)}
    (hl : l ∈ layers σ L d U) :
    ∃ t < d, l.map (fun g => (g.1, g.2.1)) = matchingEdges L (σ t) := by
  have hm : l.map (fun g => (g.1, g.2.1)) ∈
      (layers σ L d U).map (List.map fun g => (g.1,g.2.1)) := List.mem_map_of_mem hl
  rw [(layers_spec σ L d U).1] at hm
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  exact ⟨t, List.mem_range.mp ht, he.symm⟩

/-- Distinct occurrences share no wire, even if they carry identical
unitary matrices. -/
theorem layer_disjoint {U : Gates σ L d} {l : List (Occurrence L)} (hl : l ∈ layers σ L d U) :
    l.Pairwise (fun g h =>
      g.1 ≠ h.1 ∧ g.1 ≠ h.2.1 ∧ g.2.1 ≠ h.1 ∧ g.2.1 ≠ h.2.1) := by
  obtain ⟨t, _, he⟩ := layer_edges hl
  have hp : (matchingEdges L (σ t)).Pairwise (fun a b =>
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) :=
    (matchingEdges_nodup L (σ t)).pairwise_of_forall_ne
      (fun _ ha _ hb => matchingEdges_disjoint ha hb)
  rwa [← he, List.pairwise_map] at hp

theorem layers_valid (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    ∀ l ∈ layers σ L d U, ValidLayer l := by
  intro l hl
  obtain ⟨t, _, he⟩ := layer_edges hl
  have hs (g : Occurrence L) (hg : g ∈ l) : (g.1,g.2.1) ∈ matchingEdges L (σ t) :=
    he ▸ List.mem_map_of_mem hg
  exact ⟨fun g hg => matchingEdges_proper (hs g hg),
    fun a ha b hb => matchingEdges_disjoint (hs a ha) (hs b hb)⟩

theorem layers_map_congr {U V : Gates σ L d} (f : Gate EdgeSpace → β)
    (h : ∀ k, f (U k) = f (V k)) :
    (layers σ L d U).map (List.map fun g => (g.1, g.2.1, f g.2.2)) =
    (layers σ L d V).map (List.map fun g => (g.1, g.2.1, f g.2.2)) := by
  rw [layers, layers, segment_map, segment_map]
  congr 1
  rw [zipGates, zipGates, List.map_map, List.map_map]
  exact List.map_congr_left fun k _ => by simp only [Function.comp_apply, h]

theorem apply_layers (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    applyLayers (layers σ L d U) (ketZero (Site L)) = state σ L d U := by
  rw [applyLayers_flatten, layers_flatten]
  rfl

/-- Factorization of the actual Walsh coefficients for separated
subsets, independently of the matching permutation or phases. -/
theorem light_cone_factorization (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d)
    {A B : Finset (Site L)} (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*d < gridDist a b) :
    walsh (born σ L d U) (A ∪ B) =
      walsh (born σ L d U) A * walsh (born σ L d U) B := by
  unfold born
  rw [← apply_layers]
  exact layered_light_cone_factorization _ (layers_valid σ L d U)
    (by rw [layers_length]; exact hsep)

theorem localMoments (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d)
    (block : Site L → Point)
    (hsep : ∀ x y : Site L, ¬ touch (block x) (block y) → 2*d < gridDist x y) :
    LocalMoments block (walsh (born σ L d U)) := by
  intro A B hAB
  exact light_cone_factorization σ L d U fun a ha b hb => hsep a b (hAB a ha b hb)

end
end Paper.CycleCircuit
