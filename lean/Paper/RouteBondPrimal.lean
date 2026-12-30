import Paper.RouteBondDefs
import Paper.ReviewWholePlanar

/-!
# The two connected sides and minimality of the primal edge cut

Deleting the full cut separates the augmented grid into the specified
two components. A surviving cut edge joins these same two components
after any smaller deletion.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer

variable {n : ℕ} {V : Finset Point} {C : Finset (Point × Point)} {x y : Point}

theorem diagonal_symm (h : diagonal V x y) : diagonal V y x :=
  ⟨touch_symm h.1,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩

theorem augmented_symm (h : augmented V x y) : augmented V y x :=
  h.imp (fun p => ⟨Ne.symm p.1,side_symm p.2⟩) diagonal_symm

theorem diagonal_ne (h : diagonal V x y) : x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  refine ⟨fun he => h.2.2.2.1 ?_, fun he => h.2.2.2.1 ?_⟩
  · rw [he]
    exact h.2.2.1
  · rw [← he]
    exact h.2.1

/-- The other diagonal of the same square cannot be present. -/
theorem single_diagonal (h : diagonal V x y) :
    ¬diagonal V (x.1,y.2) (y.1,x.2) :=
  fun h' => h.2.2.2.1 h'.2.1

/-- A corner step uses the added diagonal or goes around one of the
two other corners of the same square, staying inside the region. -/
theorem corner_step (hx : x ∈ V) (hy : y ∈ V) (ht : touch x y) :
    diagonal V x y ∨ ∃ z ∈ V, side x z ∧ side z y := by
  by_cases h : (x.1,y.2) ∈ V
  · exact Or.inr ⟨_,h,⟨⟨by omega,by omega,ht.2.2⟩,Or.inl rfl⟩,
      ⟨⟨ht.1,ht.2.1,by dsimp; omega⟩,Or.inr rfl⟩⟩
  by_cases h' : (y.1,x.2) ∈ V
  · exact Or.inr ⟨_,h',⟨⟨ht.1,ht.2.1,by dsimp; omega⟩,Or.inr rfl⟩,
      ⟨⟨by omega,by omega,ht.2.2⟩,Or.inl rfl⟩⟩
  exact Or.inl ⟨ht,hx,hy,h,h'⟩

private theorem side_step {S : Finset Point} {f : Point → Prop}
    (hf : ConstantOnEdges (augmented V) S f)
    (hx : x ∈ S) (hy : y ∈ S) (ht : side x y) : f x ↔ f y := by
  by_cases he : x = y
  · rw [he]
  exact hf _ hx _ hy (Or.inl ⟨he,ht⟩)

theorem augmented_inside (hi : island touch V) : island (augmented V) V := by
  refine ⟨hi.1,?_⟩
  intro a ha b hb f hf
  apply hi.2 _ ha _ hb f
  intro x hx y hy hxy
  rcases corner_step hx hy hxy with h | ⟨z,hz,h₁,h₂⟩
  · exact hf _ hx _ hy (Or.inr h)
  exact (side_step hf hx hz h₁).trans (side_step hf hz hy h₂)

theorem augmented_outside (ho : island side (grid n \ V)) :
    island (augmented V) (grid n \ V) :=
  ⟨ho.1,fun a ha b hb f hf => ho.2 a ha b hb f
    (fun _ hx _ hy ht => side_step hf hx hy ht)⟩

theorem augmented_connected (V : Finset Point) (hn : 0 < n) :
    island (augmented V) (grid n) :=
  ⟨⟨(0,0),grid_mem.mpr ⟨hn,hn⟩⟩,fun _ ha _ hb f hf =>
    ReviewWhole.grid_link ha hb f (fun _ hx _ hy ht => side_step hf hx hy ht)⟩

theorem augmented_cut (hx : x ∈ V) (hy : y ∈ grid n \ V) :
    augmented V x y ↔ (x,y) ∈ cut n V := by
  rw [mem_cut]
  have hn : y ∉ V := (mem_sdiff.mp hy).2
  exact ⟨fun h => ⟨hx,hy,h.elim And.right (fun d => False.elim (hn d.2.2.1))⟩,
    fun h => Or.inl ⟨fun he => hn (he ▸ hx),h.2.2⟩⟩

theorem cut_nonempty (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) : (cut n V).Nonempty := by
  obtain ⟨a,ha⟩ := hi.1
  obtain ⟨p,hp⟩ := ho.1
  obtain ⟨x,hx⟩ := ReviewWhole.rim_nonempty hv ha hp
  obtain ⟨hx,y,hy,hs⟩ := rim_mem.mp hx
  exact ⟨(x,y),mem_cut.mpr ⟨hx,hy,hs⟩⟩

private theorem same_side (hc : C ⊆ cut n V) (h : x ∈ V ↔ y ∈ V) :
    weight C x y = 0 := by
  apply if_neg
  rintro (hm | hm)
  · obtain ⟨hx,hy,_⟩ := mem_cut.mp (hc hm)
    exact (mem_sdiff.mp hy).2 (h.mp hx)
  obtain ⟨hy,hx,_⟩ := mem_cut.mp (hc hm)
  exact (mem_sdiff.mp hx).2 (h.mpr hy)

private theorem after_deletion (hc : C ⊆ cut n V)
    {S : Finset Point} (hs : island (augmented V) S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ∈ V ↔ y ∈ V) :
    island (remaining V C) S :=
  ⟨hs.1, fun _ ha _ hb f hf => hs.2 _ ha _ hb f
    (fun _ hx _ hy he => hf _ hx _ hy ⟨he,same_side hc (h _ hx _ hy)⟩)⟩

theorem remaining_inside (hc : C ⊆ cut n V) (hi : island touch V) :
    island (remaining V C) V :=
  after_deletion hc (augmented_inside hi) (fun _ hx _ hy => iff_of_true hx hy)

theorem remaining_outside (hc : C ⊆ cut n V) (ho : island side (grid n \ V)) :
    island (remaining V C) (grid n \ V) :=
  after_deletion hc (augmented_outside ho) (fun _ hx _ hy =>
    iff_of_false (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2)

private theorem cut_separates (n : ℕ) (V : Finset Point) :
    ConstantOnEdges (remaining V (cut n V)) (grid n) (fun x => x ∈ V) := by
  intro x hx y hy he
  have hs : ¬ ((x,y) ∈ cut n V ∨ (y,x) ∈ cut n V) := by
    intro h
    simpa [weight,h] using he.2
  exact ⟨fun h => Classical.byContradiction fun h' =>
    hs (Or.inl ((augmented_cut h (mem_sdiff.mpr ⟨hy,h'⟩)).mp he.1)),
    fun h => Classical.byContradiction fun h' =>
    hs (Or.inr ((augmented_cut h (mem_sdiff.mpr ⟨hx,h'⟩)).mp (augmented_symm he.1)))⟩

/-- After all cut edges are deleted, two grid points are connected
exactly when they lie on the same side of the cut. -/
theorem two_components (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) (hx : x ∈ grid n) (hy : y ∈ grid n) :
    linked (remaining V (cut n V)) (grid n) x y ↔ (x ∈ V ↔ y ∈ V) := by
  refine ⟨fun h => h _ (cut_separates n V),fun h => ?_⟩
  by_cases h' : x ∈ V
  · exact linked_mono ((remaining_inside (Subset.refl (cut n V)) hi).2 _ h' _ (h.mp h')) hv
  exact linked_mono ((remaining_outside (Subset.refl (cut n V)) ho).2 _
    (mem_sdiff.mpr ⟨hx,h'⟩) _ (mem_sdiff.mpr ⟨hy,mt h.mpr h'⟩)) sdiff_subset

theorem cut_disconnects (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) : ¬island (remaining V (cut n V)) (grid n) := by
  obtain ⟨a,ha⟩ := hi.1
  obtain ⟨b,hb⟩ := ho.1
  intro h
  exact (mem_sdiff.mp hb).2 ((h.2 _ (hv ha) _ (mem_sdiff.mp hb).1 _ (cut_separates n V)).mp ha)

/-- A surviving cut edge joins the two intact sides. -/
theorem cut_minimal (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) (hc : C ⊂ cut n V) :
    island (remaining V C) (grid n) := by
  obtain ⟨⟨a,b⟩,he,hn⟩ := exists_of_ssubset hc
  obtain ⟨ha,hb,_⟩ := mem_cut.mp he
  have hb' := (mem_sdiff.mp hb).1
  have hr : remaining V C a b := by
    refine ⟨(augmented_cut ha hb).mpr he, if_neg ?_⟩
    rintro (h | h)
    · exact hn h
    exact (mem_sdiff.mp hb).2 (mem_cut.mp (hc.1 h)).1
  refine ⟨⟨a,hv ha⟩,?_⟩
  intro x hx y hy f hf
  have all (z : Point) (hz : z ∈ grid n) : f z ↔ f a := by
    by_cases h : z ∈ V
    · exact linked_mono ((remaining_inside hc.1 hi).2 _ h _ ha) hv _ hf
    have hz' := mem_sdiff.mpr ⟨hz,h⟩
    exact (linked_mono ((remaining_outside hc.1 ho).2 _ hz' _ hb) sdiff_subset _ hf).trans
      (hf _ (hv ha) _ hb' hr).symm
  exact (all x hx).trans (all y hy).symm

end Paper.RouteBond
