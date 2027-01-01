import Paper.ContourSplitDefs

/-!
# The primal to dual edge correspondence

A shared edge has a unique positively oriented pair of sites, and the wall
condition checks exactly those two sites. The statements use integer
coordinates, including the axes and vertices outside the physical grid.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point badEdges)
open DepthGeometry (gridEdges mem_gridEdges inc disagreements)

noncomputable section

variable {x y u v : ℤ} {W S : Finset Point} {e : FinalLayer.Edge}

@[simp] theorem horizontal_inj : horizontal x y = horizontal u v ↔ x = u ∧ y = v := by
  simp only [horizontal, Sym2.eq_iff, Prod.mk.injEq]
  omega

@[simp] theorem vertical_inj : vertical x y = vertical u v ↔ x = u ∧ y = v := by
  simp only [vertical, Sym2.eq_iff, Prod.mk.injEq]
  omega

@[simp] theorem horizontal_ne_vertical : horizontal x y ≠ vertical u v := by
  intro he
  simp only [horizontal, vertical, Sym2.eq_iff, Prod.mk.injEq] at he
  omega

@[simp] theorem vertical_ne_horizontal : vertical x y ≠ horizontal u v :=
  horizontal_ne_vertical.symm

@[simp] theorem dual_inc_true (p : Point) :
    dual (p, inc true p) = horizontal p.1 (p.2 + 1) := by
  simp [dual, inc, FinalLayer.atLine, FinalLayer.coord]

@[simp] theorem dual_inc_false (p : Point) :
    dual (p, inc false p) = vertical (p.1 + 1) p.2 := by
  simp [dual, inc, FinalLayer.atLine, FinalLayer.coord]

theorem dual_inj (W : Finset Point) : Set.InjOn dual (gridEdges W : Set FinalLayer.Edge) := by
  rintro ⟨p,q⟩ h ⟨a,b⟩ h' he
  obtain ⟨_,_,i,rfl⟩ := mem_gridEdges.mp h
  obtain ⟨_,_,j,rfl⟩ := mem_gridEdges.mp h'
  cases i <;> cases j <;> simp at he <;>
    exact congrArg (fun x => (x, _)) (Prod.ext he.1 he.2)

theorem mem_dual_walls (he : e ∈ gridEdges W) :
    dual e ∈ walls W S ↔ ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
  rw [walls, mem_image]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨hmem, hne⟩ := mem_filter.mp hf
    exact dual_inj W hmem he h ▸ hne
  · exact fun h => ⟨e, mem_filter.mpr ⟨he, h⟩, rfl⟩

theorem card_walls (W S : Finset Point) : (walls W S).card = disagreements W S :=
  card_image_of_injOn ((dual_inj W).mono (filter_subset _ _))

theorem walls_subset (W S : Finset Point) : walls W S ⊆ internal W :=
  image_mono dual (filter_subset _ _)

theorem mem_horizontal : horizontal x y ∈ internal W ↔ cell W (x,y) ∧ cell W (x,y-1) := by
  rw [internal, mem_image]
  constructor
  · rintro ⟨⟨p,q⟩,hpq,h⟩
    obtain ⟨hp,hq,i,rfl⟩ := mem_gridEdges.mp hpq
    cases i <;> simp only [dual_inc_true, dual_inc_false, vertical_ne_horizontal,
      horizontal_inj] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [cell, inc, FinalLayer.atLine, FinalLayer.coord, hp] at hq ⊢
    exact ⟨by omega,hq⟩
  · rintro ⟨⟨_,_,h⟩,⟨hx,hy,h'⟩⟩
    let p : Point := (x.toNat,(y-1).toNat)
    have he : inc true p = (x.toNat,y.toNat) := by
      change (x.toNat,(y-1).toNat + 1) = _
      apply Prod.ext <;> simp only
      omega
    refine ⟨(p,inc true p),mem_gridEdges.mpr ⟨h',he.symm ▸ h,true,rfl⟩,?_⟩
    simp only [dual_inc_true, horizontal_inj, p]
    omega

theorem mem_vertical : vertical x y ∈ internal W ↔ cell W (x,y) ∧ cell W (x-1,y) := by
  rw [internal, mem_image]
  constructor
  · rintro ⟨⟨p,q⟩,hpq,h⟩
    obtain ⟨hp,hq,i,rfl⟩ := mem_gridEdges.mp hpq
    cases i <;> simp only [dual_inc_true, dual_inc_false, horizontal_ne_vertical,
      vertical_inj] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [cell, inc, FinalLayer.atLine, FinalLayer.coord, hp] at hq ⊢
    exact ⟨by omega,hq⟩
  · rintro ⟨⟨_,_,h⟩,⟨hx,hy,h'⟩⟩
    let p : Point := ((x-1).toNat,y.toNat)
    have he : inc false p = (x.toNat,y.toNat) := by
      change ((x-1).toNat + 1,y.toNat) = _
      apply Prod.ext <;> simp only
      omega
    refine ⟨(p,inc false p),mem_gridEdges.mpr ⟨h',he.symm ▸ h,false,rfl⟩,?_⟩
    simp only [dual_inc_false, vertical_inj, p]
    omega
theorem mem_horizontal_walls (h : horizontal x y ∈ internal W) :
    horizontal x y ∈ walls W S ↔ ¬ (cell S (x,y) ↔ cell S (x,y-1)) := by
  obtain ⟨⟨p,q⟩,hpq,he⟩ := mem_image.mp h
  rw [← he, mem_dual_walls hpq]
  obtain ⟨_,_,i,rfl⟩ := mem_gridEdges.mp hpq
  cases i <;> simp only [dual_inc_true, dual_inc_false, vertical_ne_horizontal,
    horizontal_inj] at he
  obtain ⟨rfl,rfl⟩ := he
  have hh : 0 ≤ (p.2 : ℤ) + 1 := by omega
  simp [cell, inc, FinalLayer.atLine, FinalLayer.coord, hh, iff_comm]

theorem mem_vertical_walls (h : vertical x y ∈ internal W) :
    vertical x y ∈ walls W S ↔ ¬ (cell S (x,y) ↔ cell S (x-1,y)) := by
  obtain ⟨⟨p,q⟩,hpq,he⟩ := mem_image.mp h
  rw [← he, mem_dual_walls hpq]
  obtain ⟨_,_,i,rfl⟩ := mem_gridEdges.mp hpq
  cases i <;> simp only [dual_inc_true, dual_inc_false, horizontal_ne_vertical,
    vertical_inj] at he
  obtain ⟨rfl,rfl⟩ := he
  have hh : 0 ≤ (p.1 : ℤ) + 1 := by omega
  simp [cell, inc, FinalLayer.atLine, FinalLayer.coord, hh, iff_comm]

theorem internal_cases {d : Edge} (h : d ∈ internal W) :
    ∃ x y, d = horizontal x y ∨ d = vertical x y := by
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,i,rfl⟩ := mem_gridEdges.mp hpq
  cases i
  · exact ⟨_,_,.inr (dual_inc_false p)⟩
  · exact ⟨_,_,.inl (dual_inc_true p)⟩

theorem internal_step {a b : Vertex} (h : s(a,b) ∈ internal W) : step a b := by
  obtain ⟨x,y,h | h⟩ := internal_cases h
  · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [step]
  · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [step]

theorem step_ne {a b : Vertex} (h : step a b) : a ≠ b := by
  rintro rfl
  simp [step] at h

end

end Paper.ContourSplit
