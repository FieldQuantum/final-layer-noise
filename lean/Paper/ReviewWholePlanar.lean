import Paper.CycleCircuitHoleDefs
import FinalLayer.Separation

/-!
# SM S3, path-side boundary and the distance witness

The boundary argument uses the discrete primitive on the open grid.
These lemmas also identify the two connected sides of the cut and the
three alternatives used in the manuscript's geometric argument.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset FinalLayer
open Paper.CoarseGrid (natDist)
open Paper.CycleCircuit (blockGap)
noncomputable section

variable {n R : ℕ} {p a b : Point} {V A C B P : Finset Point}

/-- Side paths can reach the corner without stepping outside the grid. -/
theorem grid_link (ha : a ∈ grid n) (hb : b ∈ grid n) : linked side (grid n) a b := by
  intro f hf
  have h (x : Point) (hx : x ∈ grid n) : f x ↔ f (0,0) := by
    obtain ⟨i,j⟩ := x
    obtain ⟨hi,hj⟩ := grid_mem.mp hx
    have hrow (k : ℕ) (hk : k < n) : f (i,k) ↔ f (i,0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (hf (i,k+1) (grid_mem.mpr ⟨hi,hk⟩) (i,k) (grid_mem.mpr ⟨hi,by omega⟩)
          (by simp [side,touch]; omega)).trans (ih (by omega))
    have hcol (k : ℕ) (hk : k < n) : f (k,0) ↔ f (0,0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (hf (k+1,0) (grid_mem.mpr ⟨hk,by omega⟩) (k,0) (grid_mem.mpr ⟨by omega,by omega⟩)
          (by simp [side,touch]; omega)).trans (ih (by omega))
    exact (hrow j hj).trans (hcol i hi)
  exact (h a ha).trans (h b hb).symm

theorem rim_nonempty (hv : V ⊆ grid n) (ha : a ∈ V) (hp : p ∈ grid n \ V) :
    (rim (grid n) V).Nonempty := by
  have he : ∃ x ∈ V, ∃ y ∈ grid n \ V, side x y := by
    by_contra! hn
    have hc : ConstantOnEdges side (grid n) (fun x => x ∈ V) := by
      intro x hx y hy hs
      constructor
      · exact fun h => Classical.byContradiction fun h' => hn x h y (mem_sdiff.mpr ⟨hy,h'⟩) hs
      · exact fun h => Classical.byContradiction fun h' =>
          hn y h x (mem_sdiff.mpr ⟨hx,h'⟩) (side_symm hs)
    exact (mem_sdiff.mp hp).2 ((grid_link (hv ha) (mem_sdiff.mp hp).1 _ hc).mp ha)
  obtain ⟨x,h⟩ := he
  exact ⟨x,rim_mem.mpr h⟩

/-- If all the outward cut edges meet a single side component, every
other component of the complement would contradict connectivity of the grid. -/
theorem outside_island (hp : p ∈ grid n \ V)
    (h : ∀ x ∈ V, ∀ y ∈ grid n \ V, side x y → linked side (grid n \ V) p y) :
    island side (grid n \ V) := by
  let S := grid n \ V
  let T := piece side S p
  have ht : T ⊆ S := piece_subset
  have hc : ConstantOnEdges side (grid n) (fun x => x ∈ V ∨ x ∈ T) := by
    have step (x : Point) (y : Point) (hy : y ∈ grid n) (he : side x y)
        (hx : x ∈ V ∨ x ∈ T) : y ∈ V ∨ y ∈ T := by
      by_cases hy' : y ∈ V
      · exact Or.inl hy'
      have hs : y ∈ S := mem_sdiff.mpr ⟨hy,hy'⟩
      right
      rcases hx with h' | h'
      · exact piece_mem.mpr ⟨hs,h x h' y hs he⟩
      · exact (piece_closed (ht h') hs he).mp h'
    exact fun x hx y hy he => ⟨step x y hy he,step y x hx (side_symm he)⟩
  have he : S = T := by
    refine Subset.antisymm ?_ ht
    intro x hx
    have h' := (grid_link (mem_sdiff.mp hp).1 (mem_sdiff.mp hx).1 _ hc).mp
      (Or.inr (show p ∈ T from piece_self hp))
    exact h'.resolve_left (mem_sdiff.mp hx).2
  change island side S
  rw [he]
  exact piece_island side hp

/-- The exact component searches of the path-side boundary lemma.
The cut-facing rim is connected, nonempty and entirely marked. -/
theorem path_boundary (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hp : p ∈ grid n \ A)
    (hm : markedBoundary (grid n) A B) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let W := rim (grid n) V
    V ⊆ grid n ∧ a ∈ V ∧ b ∈ V ∧ p ∉ V ∧ island touch V ∧ island side (grid n \ V) ∧
    (∀ x ∈ V, ∀ y ∈ grid n \ V, side x y → y ∈ U) ∧ island touch W ∧ W ⊆ B := by
  intro U V W
  have hu : U ⊆ grid n \ A := piece_subset
  have hv : V ⊆ grid n \ U := piece_subset
  have hv' : V ⊆ grid n := hv.trans sdiff_subset
  have h₀ : A ⊆ grid n \ U := fun _ h =>
    mem_sdiff.mpr ⟨hs h,fun h' => (mem_sdiff.mp (hu h')).2 h⟩
  have he : ∀ x ∈ V, ∀ y ∈ grid n \ V, side x y → y ∈ U := by
    intro x hx y hy hxy
    by_contra h
    have hy' : y ∈ grid n \ U := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h⟩
    exact (mem_sdiff.mp hy).2 ((piece_closed (hv hx) hy' hxy.1).mp hx)
  have ho : U ⊆ grid n \ V := fun _ h => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (hu h)).1,fun hvx => (mem_sdiff.mp (hv hvx)).2 h⟩
  have hconn : island touch V := piece_island touch (h₀ ha)
  have hp' := ho (piece_self hp)
  have hlink : ∀ x ∈ V, ∀ y ∈ grid n \ V, side x y → linked side (grid n \ V) p y :=
    fun x hx y hy h => linked_mono ((piece_island side hp).2 p (piece_self hp) y
      (he x hx y hy h)) ho
  have ha' : a ∈ V := piece_self (h₀ ha)
  refine ⟨hv',ha',piece_mem.mpr ⟨h₀ hb,linked_mono hab h₀⟩,(mem_sdiff.mp hp').2,hconn,
    outside_island hp' hlink,he,⟨rim_nonempty hv' ha' hp',
      fun _ hx _ hy => rim_link hv' hconn hlink hx hy⟩,?_⟩
  intro x hx
  obtain ⟨h,y,hy,hxy⟩ := rim_mem.mp hx
  have hy' := he x h y hy hxy
  refine hm x ?_ y (hu hy') hxy
  by_contra hxa
  have hx' : x ∈ grid n \ A := mem_sdiff.mpr ⟨hv' h,hxa⟩
  exact (mem_sdiff.mp (hv h)).2 ((piece_closed hx' (hu hy') hxy).mpr hy')

end
end Paper.ReviewWhole
