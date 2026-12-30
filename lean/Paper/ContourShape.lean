import Paper.ContourShapeTurns

/-!
# Active-slice chart for the contour estimate

For any slice satisfying the geometric hypotheses before enlargement this
gives a uniform count of roots, directed arc starts and exceptional starts,
with the closing segment and normality conclusions for ordinary short arcs.
The statements apply to arbitrary endpoint pairs in range, independently
of how an arc is split off, reversed, or chosen from a wall set.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Finset Paper.DepthGeometry Paper.ContourSplit

variable {ℓ k : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {u x v y : Vertex}

theorem interior_root (hi : ContourSplit.interior (active V I a) v) :
    v ∈ V.sites.image pos := by
  obtain ⟨hx,hy,hp⟩ := hi.1
  refine mem_image.mpr ⟨_,active_subset V I a hp,?_⟩
  simp [pos,hx,hy]

theorem Slice.classify (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hu : (u,x) ∈ starts V I a) (hv : (v,y) ∈ starts V I a) (hn : Near k u v) :
    ((u,x) ∈ exceptional V I a k ∧ (v,y) ∈ exceptional V I a k) ∨
      Agree (active V I a) u x v y := by
  have ha := h.mem_starts.mp hu
  have hb := h.mem_starts.mp hv
  rcases h.flat_or_exceptional hk ha with h₁ | h₁
  · exact Or.inr (h₁.agree hn ha hb)
  rcases h.flat_or_exceptional hk hb with h₂ | h₂
  · exact Or.inr (h₂.agree hn.symm hb ha).symm
  exact Or.inl ⟨h₁,h₂⟩

noncomputable def Slice.chart (h : Slice ℓ V I a) :
    Chart (active V I a) V.sites.card
      (2*((V.axis true).card + (V.axis false).card) + I.card*ℓ) (4+4*I.card) where
  roots := V.sites.image pos
  F := (starts V I a).image Prod.fst
  pairs := starts V I a
  bad := fun k => starts V I a ∩ exceptional V I a k
  axis := normal (active V I a)
  roots_card := card_image_le
  F_card := card_image_le.trans h.starts_card
  pairs_card := h.starts_card
  bad_card := fun k => (card_le_card inter_subset_right).trans (exceptional_card V I a k)
  root_mem := fun _ => interior_root
  pair_mem := fun _ _ hu he => h.mem_starts.mpr ⟨hu,he⟩
  classify := by
    intro k hk u x v y hu hv h₁ h₂
    rcases h.classify hk hu hv ⟨h₁,h₂⟩ with ⟨h₃,h₄⟩ | ha
    · exact Or.inl ⟨mem_inter.mpr ⟨hu,h₃⟩,mem_inter.mpr ⟨hv,h₄⟩⟩
    · exact Or.inr ⟨mem_image_of_mem Prod.fst hu,mem_image_of_mem Prod.fst hv,ha⟩

end Paper.ContourShape
