import Paper.ContourSplitMass

/-!
# Level cuts and orientation

For any collection of nonzero winding values, its level set on the physical
sites has boundary contained in the original contour. If such a value
occurs anywhere, an extremal cell supplies a crossing in a direction
unaffected by the closing segment. The physical cut is therefore nonempty.
Minimality then forces it to equal the entire original contour.
-/

set_option autoImplicit false

namespace Paper.ContourSplit.Winding

open Finset
open FinalLayer (Point)

noncomputable section

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex}
  {x y : ℤ} {P : ℤ → Prop}

open scoped Classical in
def level (W : Finset Point) (l : List Vertex) (P : ℤ → Prop) :=
  W.filter fun p => P (wind l p.1 p.2)

theorem level_subset (W : Finset Point) (l : List Vertex) (P : ℤ → Prop) :
    level W l P ⊆ W := by
  classical
  exact filter_subset _ _

theorem cell_level (h : cell W (x,y)) :
    cell (level W l P) (x,y) ↔ P (wind l x y) := by
  classical
  obtain ⟨hx,hy,hm⟩ := h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [cell,level,mem_filter,hx,hy,hm,Int.toNat_of_nonneg,true_and]

theorem horizontal_level (h : horizontal x y ∈ internal W) :
    horizontal x y ∈ walls W (level W l P) ↔
      ¬(P (wind l x y) ↔ P (wind l x (y-1))) := by
  rw [mem_horizontal_walls h,cell_level (mem_horizontal.mp h).1,
    cell_level (mem_horizontal.mp h).2]

theorem vertical_level (h : vertical x y ∈ internal W) :
    vertical x y ∈ walls W (level W l P) ↔
      ¬(P (wind l (x-1) y) ↔ P (wind l x y)) := by
  rw [mem_vertical_walls h,cell_level (mem_vertical.mp h).1,
    cell_level (mem_vertical.mp h).2]
  exact not_congr iff_comm

theorem Across.mem {e : Edge} (h : Across C e (x-y)) (hn : ¬(P x ↔ P y)) : e ∈ C := by
  rcases h with ⟨_,he⟩|⟨hm,_⟩
  · exact (hn (by rw [sub_eq_zero.mp he])).elim
  · exact hm

theorem level_walls_subset (ht : Trace C l) (hs : straight W (start l) (finish l))
    (P : ℤ → Prop) : walls W (level W l P) ⊆ C := by
  intro e he
  have hi := walls_subset W _ he
  obtain ⟨x,y,rfl|rfl⟩ := internal_cases hi
  · exact (across_horizontal ht hs (.inl hi)).mem ((horizontal_level hi).mp he)
  · exact (across_vertical ht hs (.inl hi)).mem ((vertical_level hi).mp he)

theorem crossing_exists (hp : ¬ P 0) (hex : ∃ x y, P (wind l x y)) :
    (∃ x y, ¬(P (wind l x y) ↔ P (wind l x (y-1)))) ∧
    (∃ x y, ¬(P (wind l (x-1) y) ↔ P (wind l x y))) := by
  classical
  obtain ⟨n,hn⟩ := box_exists l
  let F := (box n).filter fun v => P (wind l v.1 v.2)
  have hf (p : Vertex) : p ∈ F ↔ P (wind l p.1 p.2) := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    by_contra he
    rw [wind_outside hn he] at h
    exact hp h
  obtain ⟨x,y,hp'⟩ := hex
  have hne : F.Nonempty := ⟨(x,y),(hf _).mpr hp'⟩
  constructor
  · obtain ⟨⟨u,v⟩,hm,hmax⟩ := exists_max_image F Prod.snd hne
    refine ⟨u,v+1,fun h => ?_⟩
    rw [add_sub_cancel_right] at h
    have hle := hmax (u,v+1) ((hf _).mpr (h.mpr ((hf _).mp hm)))
    omega
  · obtain ⟨⟨u,v⟩,hm,hmax⟩ := exists_max_image F Prod.fst hne
    refine ⟨u+1,v,fun h => ?_⟩
    rw [add_sub_cancel_right] at h
    have hle := hmax (u+1,v) ((hf _).mpr (h.mp ((hf _).mp hm)))
    omega

theorem level_walls (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) (hp : ¬ P 0) (hex : ∃ x y, P (wind l x y)) :
    walls W (level W l P) = C := by
  apply hc.minimal (level_walls_subset ht hs _) (walls_balanced _ _)
  obtain ⟨⟨i,j,h₁⟩,⟨u,v,h₂⟩⟩ := crossing_exists hp hex
  rcases hs with h|h
  · have he := (across_vertical (i := u) (j := v) ht (Or.inl h) (.inr h.1)).mem h₂
    exact ⟨_,(vertical_level (hc.shared he)).mpr h₂⟩
  · have he := (across_horizontal (i := i) (j := j) ht (Or.inr h) (.inr h.1)).mem h₁
    exact ⟨_,(horizontal_level (hc.shared he)).mpr h₁⟩

/-- Two properties of integer winding values whose level changes cannot
occur on the same unit step cannot both occur on this contour. -/
theorem disjoint_levels {Q : ℤ → Prop} (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l))
    (hp : ¬ P 0) (hq : ¬ Q 0)
    (hsep : ∀ x y : ℤ, (x-y = 1 ∨ x-y = -1) →
      ¬(P x ↔ P y) → ¬(Q x ↔ Q y) → False)
    (hex : ∃ x y, P (wind l x y)) (hey : ∃ x y, Q (wind l x y)) : False := by
  have hp' := level_walls hc ht hs hp hex
  have hq' := level_walls hc ht hs hq hey
  obtain ⟨e,he⟩ := hc.nonempty
  have hi := hc.shared he
  have hem : e ∈ walls W (level W l P) := hp'.symm ▸ he
  have hen : e ∈ walls W (level W l Q) := hq'.symm ▸ he
  obtain ⟨i,j,rfl|rfl⟩ := internal_cases hi
  · have hd := ((across_horizontal ht hs (.inl hi)).resolve_left (fun h => h.1 he)).2
    exact hsep _ _ hd ((horizontal_level hi).mp hem) ((horizontal_level hi).mp hen)
  · have hd := ((across_vertical ht hs (.inl hi)).resolve_left (fun h => h.1 he)).2
    exact hsep _ _ hd ((vertical_level hi).mp hem) ((vertical_level hi).mp hen)

theorem one_sign (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) :
    (∀ x y, 0 ≤ wind l x y) ∨ (∀ x y, wind l x y ≤ 0) := by
  by_contra! h
  obtain ⟨hn,hp⟩ := h
  exact disjoint_levels (P := (0 < ·)) (Q := (· < 0)) hc ht hs (by simp) (by simp)
    (by intro x y h h₁ h₂; omega) hp hn

theorem unit_wind (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) (i j : ℤ) :
    -1 ≤ wind l i j ∧ wind l i j ≤ 1 := by
  by_contra h
  apply disjoint_levels (P := (· ≠ 0)) (Q := fun x => x < -1 ∨ 1 < x) hc ht hs
    (by simp) (by simp)
  · intro x y hd h₁ h₂
    omega
  · exact ⟨i,j,by omega⟩
  · exact ⟨i,j,by omega⟩

end

end Paper.ContourSplit.Winding
