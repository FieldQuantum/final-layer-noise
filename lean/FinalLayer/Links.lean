import FinalLayer.Mobius

/-! Finite connectivity via functions constant along edges. This lets us use both colors and potentials without choosing paths. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {X : Type*} [DecidableEq X] {E : X → X → Prop}

def ConstantOnEdges (E : X → X → Prop) (S : Finset X) (f : X → Prop) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, E a b → (f a ↔ f b)

def linked (E : X → X → Prop) (S : Finset X) (a b : X) : Prop :=
  ∀ f, ConstantOnEdges E S f → (f a ↔ f b)

def island (E : X → X → Prop) (S : Finset X) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, linked E S a b

open scoped Classical in
def piece (E : X → X → Prop) (S : Finset X) (a : X) :=
  S.filter (linked E S a)

variable {S T U : Finset X} {a b c : X}

omit [DecidableEq X] in
theorem piece_mem : b ∈ piece E S a ↔ b ∈ S ∧ linked E S a b := by
  classical
  exact mem_filter

omit [DecidableEq X] in
theorem piece_subset : piece E S a ⊆ S := fun _ h => (piece_mem.mp h).1

omit [DecidableEq X] in
theorem piece_self (ha : a ∈ S) : a ∈ piece E S a :=
  piece_mem.mpr ⟨ha,fun _ _ => Iff.rfl⟩

omit [DecidableEq X] in
theorem piece_closed (hb : b ∈ S) (hc : c ∈ S) (he : E b c) :
    b ∈ piece E S a ↔ c ∈ piece E S a := by
  simp only [piece_mem, hb, hc, true_and]
  exact ⟨fun h f hf => (h f hf).trans (hf b hb c hc he),
    fun h f hf => (h f hf).trans (hf b hb c hc he).symm⟩

omit [DecidableEq X] in
theorem piece_island (E : X → X → Prop) (ha : a ∈ S) : island E (piece E S a) := by
  refine ⟨⟨a,piece_self ha⟩, ?_⟩
  intro b hb c hc f hf
  let g := fun x => x ∈ piece E S a ∧ f x
  have hg : ConstantOnEdges E S g := by
    intro x hx y hy hxy
    have hh : x ∈ piece E S a ↔ y ∈ piece E S a := piece_closed hx hy hxy
    unfold g
    by_cases h : x ∈ piece E S a
    · simp only [h,hh.mp h,true_and,hf x h y (hh.mp h) hxy]
    · simp [h,mt hh.mpr h]
  have hr := ((piece_mem.mp hb).2 g hg).symm.trans ((piece_mem.mp hc).2 g hg)
  simpa [g,hb,hc] using hr

omit [DecidableEq X] in
theorem island_closed (h : island E T) (hs : T ⊆ S)
    (hb : b ∈ T) (hc : c ∈ T) : b ∈ piece E S a ↔ c ∈ piece E S a :=
  h.2 b hb c hc (fun x => x ∈ piece E S a)
    (fun _ hx _ hy he => piece_closed (hs hx) (hs hy) he)

def blanket (E : X → X → Prop) (S : Finset X) (P : Finset X → Prop) :=
  ∀ a ∈ S, ∃ T ⊆ S, a ∈ T ∧ island E T ∧ P T

/-- Every component of an admissible set is admissible. The chosen
components recover S and their cardinalities add exactly. -/
theorem component_family {P : Finset X → Prop}
    (mono : ∀ V W : Finset X, V ⊆ W → P V → P W)
    (h : blanket E S P) :
    ∃ L : Finset (Finset X), (∀ C ∈ L, island E C ∧ P C) ∧
      L.biUnion id = S ∧ (∑ C ∈ L, C.card) = S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨∅,by simp⟩
    let C := piece E S x
    have hc : C ⊆ S := piece_subset
    have hx' : x ∈ C := piece_self hx
    have hp : P C := by
      obtain ⟨T,hs,ht,hi,hp⟩ := h x hx
      exact mono T C (fun y hy => (island_closed hi hs ht hy).mp hx') hp
    have he : S \ C ⊂ S := ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hx)).2 hx'⟩
    have hrest : blanket E (S \ C) P := by
      intro y hy
      obtain ⟨hys,hyn⟩ := mem_sdiff.mp hy
      obtain ⟨T,hs,ht,hi,htp⟩ := h y hys
      refine ⟨T,?_,ht,hi,htp⟩
      intro z hz
      exact mem_sdiff.mpr ⟨hs hz,fun hzc => hyn ((island_closed hi hs ht hz).mpr hzc)⟩
    obtain ⟨L,hL,hU,hcL⟩ := ih _ he hrest
    have hn : C ∉ L := by
      intro ha
      have : x ∈ L.biUnion id := mem_biUnion.mpr ⟨C,ha,hx'⟩
      rw [hU] at this
      exact (mem_sdiff.mp this).2 hx'
    refine ⟨insert C L, ?_, ?_, ?_⟩
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact ⟨piece_island E hx,hp⟩
      · exact hL A hA
    · rw [biUnion_insert, id_eq,hU,union_sdiff_of_subset hc]
    · rw [sum_insert hn,hcL,card_sdiff hc]
      exact Nat.add_sub_of_le (card_le_card hc)

end
end FinalLayer
