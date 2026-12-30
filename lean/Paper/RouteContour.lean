import Paper.RouteContourSplit

/-!
# S11. Physical wall decomposition with a fixed local pairing

The derivation records each ordered trail and all repeated-vertex cuts.
The result uses the same unoriented edge sets as the pressure calculation.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit
open FinalLayer (Point)
open DepthGeometry (disagreements)

noncomputable section

variable {W S : Finset Point} {p : Rule} {l : List Vertex}
  {C D : Finset Edge} {F G : Finset (Finset Edge)}

theorem singleton_contour (hc : Contour W C) : Decomposition W C {C} :=
  ⟨by simpa using hc,by simp,by simp⟩

theorem merge (hc : Decomposition W C F) (hd : Decomposition W D G) (h : Disjoint C D) :
    Decomposition W (C ∪ D) (F ∪ G) := by
  constructor
  · intro c hm
    exact (mem_union.mp hm).elim (hc.contours _) (hd.contours _)
  · rw [← hc.cover,← hd.cover]
    ext e
    simp only [mem_biUnion,mem_union]
    constructor
    · rintro ⟨c,hc|hc,he⟩
      · exact Or.inl ⟨c,hc,he⟩
      · exact Or.inr ⟨c,hc,he⟩
    · rintro (⟨c,hc,he⟩|⟨c,hc,he⟩)
      · exact ⟨c,Or.inl hc,he⟩
      · exact ⟨c,Or.inr hc,he⟩
  · intro A ha B hb hne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hc.disjoint ha hb hne
    · exact Disjoint.mono (hc.subset ha) (hd.subset hb) h
    · exact Disjoint.mono (hd.subset ha) (hc.subset hb) h.symm
    · exact hd.disjoint ha hb hne

/-- Every run of the splitting rule on an edge-simple trail is exact. -/
theorem Splits.decomposition (h : Splits W l F) (hn : (edgeList l).Nodup) :
    Decomposition W (support l) F := by
  induction h with
  | simple hs => exact singleton_contour ⟨_,hs⟩
  | cut hl _ ih =>
    obtain ⟨_,ht,hd,he⟩ := cut_support hn
    have hc := singleton_contour (show Contour W _ from ⟨_,Or.inl hl⟩)
    rw [← he]
    simpa using merge hc (ih ht) hd

theorem Trail.split (h : Trail W l) : ∃ F, Splits W l F := by
  induction l using WellFounded.induction (measure (fun t : List Vertex => t.length)).wf with
  | h l ih =>
    by_cases hn : l.dropLast.Nodup
    · exact ⟨_,Splits.simple (h.simple hn)⟩
    obtain ⟨x,v,y,z,he,hs⟩ := repeated hn
    have hne : l ≠ [] := fun h₀ => by have := h.two; simp [h₀] at this
    obtain ⟨b,rfl⟩ : ∃ b, l = (x ++ v :: (y ++ v :: z)) ++ [b] :=
      ⟨l.getLast hne,by rw [← he,List.dropLast_concat_getLast]⟩
    obtain ⟨hl,ht,_,_⟩ := h.cut hs
    have hlt : ((x ++ v :: z) ++ [b]).length < ((x ++ v :: (y ++ v :: z)) ++ [b]).length :=
      by simp; omega
    obtain ⟨F,hf⟩ := ih _ hlt ht
    simp only [List.append_assoc,List.cons_append] at hf ⊢
    exact ⟨_,Splits.cut hl hf⟩

/-- Each constructor removes a complete trail. The parameter p stays
fixed, including when a run is restarted on the remaining edges. -/
inductive Runs (W : Finset Point) (p : Rule) : Finset Edge → Finset (Finset Edge) → Prop
  | empty : Runs W p ∅ ∅
  | add {l : List Vertex} {F G : Finset (Finset Edge)} {D : Finset Edge}
      (route : Routed W p l) (cuts : Splits W l F)
      (rest : Runs W p D G) (fresh : Disjoint (support l) D) :
      Runs W p (support l ∪ D) (F ∪ G)

theorem Runs.decomposition (h : Runs W p D F) : Decomposition W D F := by
  induction h with
  | empty => exact ⟨by simp,rfl,by simp⟩
  | add hr hs _ hd ih => exact merge (hs.decomposition hr.distinct) ih hd

theorem Paired.runs (h : Paired W p D) : ∃ F, Runs W p D F := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exact ⟨_,Runs.empty⟩
    obtain ⟨l,hl,hs⟩ := h.extract hne
    obtain ⟨F,hf⟩ := hl.toTrail.split
    obtain ⟨G,hg⟩ := ih _ (sdiff_ssubset hs hl.toTrail.nonempty) (h.sdiff hl.paired)
    refine ⟨F ∪ G,?_⟩
    have hr := Runs.add hl hf hg (Finset.disjoint_left.mpr
      fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
    rwa [union_sdiff_of_subset hs] at hr

/-- The actual disagreement contours, with a fixed pairing chosen before
the first edge is followed. The length counts each marked edge once. -/
theorem decompose_walls (W S : Finset Point) :
    ∃ F, Runs W (fixed W (walls W S)) (walls W S) F ∧
      Decomposition W (walls W S) F ∧
      (∑ C ∈ F, C.card) = disagreements W S := by
  obtain ⟨F,hf⟩ := (fixed_walls W S).runs
  exact ⟨F,hf,hf.decomposition,hf.decomposition.length.trans (card_walls W S)⟩

end
end Paper.RouteContour
