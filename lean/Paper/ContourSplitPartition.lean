import Paper.ContourSplitExtract

/-!
# Exact decomposition of the physical disagreement set

The choice of decomposition can be arbitrary. The edge support, total length
and disjointness all hold before any contour weights are introduced.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point)
open DepthGeometry (disagreements)

noncomputable section

variable {W : Finset Point} {C D : Finset Edge} {F : Finset (Finset Edge)}

structure Decomposition (W : Finset Point) (D : Finset Edge)
    (F : Finset (Finset Edge)) : Prop where
  contours : ∀ C ∈ F, Contour W C
  cover : F.biUnion id = D
  disjoint : (F : Set (Finset Edge)).PairwiseDisjoint id

theorem Decomposition.subset (h : Decomposition W D F) (hc : C ∈ F) : C ⊆ D := by
  rw [← h.cover]
  exact fun _ he => mem_biUnion.mpr ⟨_,hc,he⟩

theorem Decomposition.length (h : Decomposition W D F) :
    (∑ C ∈ F, C.card) = D.card := by
  rw [← h.cover, card_biUnion h.disjoint]
  rfl

theorem decompose (hd : D ⊆ internal W) (hb : Balanced W D) :
    ∃ F, Decomposition W D F := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅,by simp,rfl,by simp⟩
    obtain ⟨C,hc,ht⟩ := extract_contour hd hb hne
    obtain ⟨F,hf⟩ := ih _ (sdiff_ssubset hc ht.nonempty)
      (sdiff_subset.trans hd) (hb.sdiff ht.balanced hc)
    refine ⟨insert C F, ?_,?_,?_⟩
    · exact (forall_mem_insert _ _ _).mpr ⟨ht,hf.contours⟩
    · rw [biUnion_insert, hf.cover, id_eq, union_sdiff_of_subset hc]
    · rw [coe_insert]
      apply hf.disjoint.insert
      intro B hB _
      exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hf.subset hB h₂)).2 h₁

/-- Every physical label assignment admits a partition into distinct simple
contours whose lengths sum to the number of unequal internal bonds. -/
theorem decompose_walls (W S : Finset Point) :
    ∃ F, Decomposition W (walls W S) F ∧
      (∑ C ∈ F, C.card) = disagreements W S := by
  obtain ⟨F,hf⟩ := decompose (walls_subset W S) (walls_balanced W S)
  exact ⟨F,hf,hf.length.trans (card_walls W S)⟩

end

end Paper.ContourSplit
