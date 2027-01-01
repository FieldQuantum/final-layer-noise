import Paper.ShellTransferPath

/-!
# Centers of unread three-by-three groups

The center of an unread group is absent from the active set for every
Walsh support union. Passing to centers preserves distinct rows or columns.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open FinalLayer hiding active
open Finset Paper.DepthProof
noncomputable section

variable {I : Type*} {K N R : ℕ} {p q : Point} {P : Finset Point}

def center (p : Point) : Point := (3*p.1+1, 3*p.2+1)

theorem center_injective : Function.Injective center := by
  intro p q h
  simp only [center, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem center_grid (hp : p ∈ grid N) : center p ∈ grid (3*N) := by
  obtain ⟨hx,hy⟩ := grid_mem.mp hp
  simp only [grid_mem, center]
  omega

theorem group_of_touch (h : touch (center p) q) : parent 3 q = p := by
  simp only [touch, center] at h
  exact Prod.ext (show q.1 / 3 = p.1 by omega) (show q.2 / 3 = p.2 by omega)

theorem center_coord (b : Bool) (p : Point) : coord b (center p) = 3 * coord b p + 1 := by
  cases b <;> rfl

/-- The same family can be counted by either of the two projections. -/
theorem centers_injOn {b : Bool} (hd : Set.InjOn (coord b) (↑P : Set Point)) :
    Set.InjOn (coord b) (↑(P.image center) : Set Point) := by
  intro a ha c hc he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
  rw [center_coord, center_coord] at he
  exact congrArg center (hd hp hq (by omega))

/-- All six thousand shells of a center are contained in its own group. -/
theorem shell_in_group [Fintype I] (hK : 12000 < K) {cell : I → Point}
    {a : ℕ} (ha : a ∈ Icc 1 6000) {x : I} (hx : x ∈ shell K cell (center p) a) :
    parent 3 (parent K (cell x)) = p := by
  have h := (mem_filter.mp hx).2
  have := (mem_Icc.mp ha).2
  exact group_of_touch (near_touch (by omega) (by omega))

/-- An unread group supplies an inactive center for every support union,
irrespective of which copy contributes each site. -/
theorem centers_unread [Fintype I] (hK : 12000 < K) {cell : I → Point}
    (hp : P ⊆ grid N) (hu : ∀ x, parent 3 (parent K (cell x)) ∉ P)
    (V : Finset I) :
    P.image center ⊆ grid (3*N) \ active (3*N) (shell K cell) V := by
  intro v hv
  obtain ⟨p, h, rfl⟩ := mem_image.mp hv
  refine mem_sdiff.mpr ⟨center_grid (hp h), fun ha => ?_⟩
  have h₁ : 1 ∈ Icc 1 (6000 : ℕ) := mem_Icc.mpr ⟨le_rfl, by decide⟩
  refine (mem_active.mp ha).2 1 h₁ (disjoint_left.mpr fun x hx _ => hu x ?_)
  rwa [shell_in_group hK h₁ hx]

/-- Group separation loses at most two blocks when expressed on the block grid. -/
theorem group_span (hs : spanAtLeast (parent 3 p) (parent 3 q) R) :
    spanAtLeast p q (3*R-2) := by
  obtain ⟨b, hb⟩ := hs
  refine ⟨b, ?_⟩
  cases b <;> simp [parent, coord] at hb ⊢ <;> omega

end
end Paper.ShellTransfer
