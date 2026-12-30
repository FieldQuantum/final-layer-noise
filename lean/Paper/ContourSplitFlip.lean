import Paper.ContourSplitPartition

/-!
# Superposing the enclosed sets modulo two

Distinct contours have disjoint edge supports. Their enclosed sites can
overlap or nest, so the site count after all flips is only a bound. In
contrast the length identity for the edges is exact.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point)
open DepthGeometry (disagreements Aligned)

noncomputable section

section

variable {α : Type*} [DecidableEq α] {A B C : Finset α} {v : α}

def flipSet (A B : Finset α) := (A \ B) ∪ (B \ A)

theorem mem_flipSet : v ∈ flipSet A B ↔ ¬(v ∈ A ↔ v ∈ B) := by
  simp only [flipSet,mem_union,mem_sdiff]
  tauto

theorem flipSet_subset (ha : A ⊆ C) (hb : B ⊆ C) : flipSet A B ⊆ C :=
  union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb)

theorem flipSet_card (A B : Finset α) : (flipSet A B).card ≤ A.card + B.card :=
  (card_le_card (flipSet_subset (subset_union_left : A ⊆ A ∪ B)
    subset_union_right)).trans (card_union_le A B)

theorem flipSet_disjoint (h : Disjoint A B) : flipSet A B = A ∪ B := by
  rw [flipSet,sdiff_eq_self_of_disjoint h,sdiff_eq_self_of_disjoint h.symm]

theorem flipSet_cancel (A B : Finset α) : flipSet A (flipSet A B) = B := by
  ext
  simp only [mem_flipSet]
  tauto

end

variable {W S : Finset Point} {θ : ℝ} {m : Fin 4} {F : Finset (Finset Edge)}

theorem walls_flip (W S T : Finset Point) :
    walls W (flipSet S T) = flipSet (walls W S) (walls W T) := by
  ext d
  rw [mem_flipSet]
  by_cases hd : d ∈ internal W
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    simp only [mem_dual_walls he,mem_flipSet]
    tauto
  · simp [mt (walls_subset W (flipSet S T) (a := d)) hd,
      mt (walls_subset W S (a := d)) hd, mt (walls_subset W T (a := d)) hd]

theorem flip_contours (hr : ∀ C ∈ F, Removable W θ C)
    (hd : (F : Set (Finset Edge)).PairwiseDisjoint id) :
    ∃ T ⊆ W, walls W T = F.biUnion id ∧
      (T.card : ℝ) * Real.log 2 ≤ θ * (∑ C ∈ F, C.card : ℕ) := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅,empty_subset _,?_,by simp⟩
    simp [walls,FinalLayer.badEdges]
  | @insert C F hn ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_not_mem (by exact hn)] at hd
    obtain ⟨A,ha,ha',ha''⟩ := hr C (mem_insert_self _ _)
    obtain ⟨B,hb,hb',hb''⟩ := ih (fun _ h => hr _ (mem_insert_of_mem h)) hd.1
    refine ⟨flipSet A B,flipSet_subset ha hb,?_,?_⟩
    · rw [walls_flip,ha',hb',biUnion_insert,flipSet_disjoint]
      · rfl
      · apply disjoint_left.mpr
        intro d h₁ h₂
        obtain ⟨D,hD,h₂⟩ := mem_biUnion.mp h₂
        exact disjoint_left.mp (hd.2 D hD) h₁ h₂
    · rw [sum_insert hn,Nat.cast_add,mul_add]
      have hle : ((flipSet A B).card : ℝ) ≤ A.card + (B.card : ℝ) := by
        exact_mod_cast flipSet_card A B
      refine (mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans ?_
      rw [add_mul]
      exact add_le_add ha'' hb''

theorem residual_walls {K : Finset (Finset Edge)}
    (hd : (F : Set (Finset Edge)).PairwiseDisjoint id) (hk : K ⊆ F) :
    flipSet (F.biUnion id) ((F \ K).biUnion id) = K.biUnion id := by
  have hd' : Disjoint ((F \ K).biUnion id) (K.biUnion id) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨C,hc,h₁⟩ := mem_biUnion.mp h₁
    obtain ⟨D,hD,h₂⟩ := mem_biUnion.mp h₂
    obtain ⟨hc,hc'⟩ := mem_sdiff.mp hc
    exact disjoint_left.mp (hd hc (hk hD) (fun he => hc' (he.symm ▸ hD))) h₁ h₂
  have he : F.biUnion id = (F \ K).biUnion id ∪ K.biUnion id := by
    ext d
    simp only [mem_biUnion,mem_union,mem_sdiff]
    constructor
    · rintro ⟨C,hc,he⟩
      by_cases h : C ∈ K
      · exact .inr ⟨C,h,he⟩
      · exact .inl ⟨C,⟨hc,h⟩,he⟩
    · rintro (⟨C,⟨hc,_⟩,he⟩ | ⟨C,hc,he⟩)
      · exact ⟨C,hc,he⟩
      · exact ⟨C,hk hc,he⟩
  rw [he]
  ext d
  have : d ∈ (F \ K).biUnion id → d ∉ K.biUnion id := fun h => disjoint_left.mp hd' h
  simp only [mem_flipSet,mem_union]
  tauto

/-- The survivors, the deleted length and the new labels. There is no
compatibility condition imposed by the upper bound on survivor subsets. -/
theorem erase_disagreements (hs : S ⊆ W) (hal : Aligned W S m) (θ : ℝ) :
    ∃ K ∈ (catalogue W m θ).powerset, ∃ Y ∈ W.powerset, ∃ deleted : ℕ,
      walls W Y = K.biUnion id ∧
      deleted + (∑ C ∈ K, C.card) = disagreements W S ∧
      ((flipSet S Y).card : ℝ) * Real.log 2 ≤ θ * deleted := by
  classical
  obtain ⟨F,hf,hlen⟩ := decompose_walls W S
  let K := F.filter fun C => ¬ Removable W θ C
  have hk : K ⊆ F := filter_subset _ _
  have hk' : K ⊆ catalogue W m θ := by
    intro C hc
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    exact mem_catalogue.mpr ⟨hf.contours _ hc,⟨S,hs,hal,hf.subset hc⟩,hn⟩
  have hr : ∀ C ∈ F \ K, Removable W θ C := by
    intro C hc
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    exact by_contra fun hn' => hn (mem_filter.mpr ⟨hc,hn'⟩)
  obtain ⟨T,ht,ht',hle⟩ :=
    flip_contours hr (hf.disjoint.subset (show (↑(F \ K) : Set (Finset Edge)) ⊆ ↑F
      from sdiff_subset))
  refine ⟨K,mem_powerset.mpr hk',flipSet S T,mem_powerset.mpr (flipSet_subset hs ht),
    ∑ C ∈ F \ K, C.card,?_,?_,?_⟩
  · rw [walls_flip,ht',← hf.cover,residual_walls hf.disjoint hk]
  · rw [sum_sdiff hk,hlen]
  · rw [flipSet_cancel]
    exact hle

end

end Paper.ContourSplit
