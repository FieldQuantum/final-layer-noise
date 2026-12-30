import Paper.RouteBondPrimal

/-!
# Separation by a dual cycle in the open rectangle

The side of a dual cycle at a primal vertex is the parity of crossings
along the path from the origin that takes all row steps first. An even
number of crossings per square makes this primitive valid on every side
edge, and the triangular faces ensure it is unchanged on added diagonals.
The two ends of a crossed edge therefore cannot be connected avoiding
the crossed edges. Minimality forces the cycle to exhaust the cut.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer

noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset (Point × Point)} {x y : Point}

/-- Crossing count modulo two, evaluated along the canonical grid path. -/
def parity (C : Finset (Point × Point)) (x : Point) : ℤ :=
  primitive (fun a b => (weight C a b : ℤ)) x % 2

theorem parity_right (C : Finset (Point × Point)) (i j : ℕ) :
    parity C (i,j+1) = (parity C (i,j) + weight C (i,j) (i,j+1)) % 2 := by
  have h := primitive_right (fun a b => (weight C a b : ℤ)) i j
  unfold parity
  omega

/-- Move the last row step past one column step, using the square's
even crossing count, and repeat to reach the canonical path. -/
theorem parity_down (hs : SquareEven n C) (i j : ℕ) (hi : i+1 < n) (hj : j < n) :
    parity C (i+1,j) = (parity C (i,j) + weight C (i,j) (i+1,j)) % 2 := by
  induction j with
  | zero =>
    unfold parity
    simp only [primitive, sum_range_succ, range_zero, sum_empty, add_zero]
    omega
  | succ j ih =>
    obtain ⟨k,hk⟩ := hs i j hi hj
    rw [weight_comm C (i+1,j+1) (i,j+1),weight_comm C (i,j+1) (i,j)] at hk
    have h₀ := ih (by omega)
    have h₁ := parity_right C i j
    have h₂ := parity_right C (i+1) j
    omega

theorem parity_side (hc : C ⊆ cut n V) (hs : SquareEven n C)
    (hx : x ∈ grid n) (hy : y ∈ grid n) (hxy : side x y) :
    parity C y = (parity C x + weight C x y) % 2 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  simp only [grid_mem,side,touch] at hx hy hxy
  have hcases : (i = k ∧ j = l) ∨ (k = i ∧ l = j+1) ∨ (i = k ∧ j = l+1) ∨
      (k = i+1 ∧ l = j) ∨ (i = k+1 ∧ j = l) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hn : ((i,j),(i,j)) ∉ C := by
      intro he
      obtain ⟨h,h',_⟩ := mem_cut.mp (hc he)
      exact (mem_sdiff.mp h').2 h
    simp [weight,hn,parity]
  · exact parity_right C _ _
  · rw [weight_comm]
    have h := parity_right C i l
    unfold parity at *
    omega
  · exact parity_down hs _ _ (by omega) (by omega)
  · rw [weight_comm]
    have h := parity_down hs k j (by omega) (by omega)
    unfold parity at *
    omega

/-- The two legs of the triangle have even total weight. In particular
its internal diagonal does not cross the cycle. -/
theorem parity_diagonal (hc : C ⊆ cut n V) (hs : SquareEven n C) (ht : TriangleEven V C)
    (hx : x ∈ grid n) (hy : y ∈ grid n) (hd : diagonal V x y) :
    parity C x = parity C y := by
  have hz : (x.1,y.2) ∈ grid n := grid_mem.mpr ⟨(grid_mem.mp hx).1,(grid_mem.mp hy).2⟩
  have t := hd.1
  have h₁ := parity_side hc hs hx hz ⟨⟨by omega,by omega,t.2.2⟩,Or.inl rfl⟩
  have h₂ := parity_side hc hs hz hy ⟨⟨t.1,t.2.1,by dsimp; omega⟩,Or.inr rfl⟩
  obtain ⟨k,hk⟩ := ht x y hd
  unfold parity at *
  omega

theorem parity_remaining (hc : C ⊆ cut n V) (hs : SquareEven n C) (ht : TriangleEven V C)
    (hx : x ∈ grid n) (hy : y ∈ grid n) (he : remaining V C x y) :
    parity C x = parity C y := by
  rcases he.1 with h | h
  · have hp := parity_side hc hs hx hy h.2
    rw [he.2] at hp
    unfold parity at *
    omega
  exact parity_diagonal hc hs ht hx hy h

/-- The two endpoints of each crossed edge lie on opposite sides. -/
theorem parity_crossing (hv : V ⊆ grid n) (hc : C ⊆ cut n V)
    (hs : SquareEven n C) (he : (x,y) ∈ C) : parity C x ≠ parity C y := by
  obtain ⟨hx,hy,hxy⟩ := mem_cut.mp (hc he)
  have h := parity_side hc hs (hv hx) (mem_sdiff.mp hy).1 hxy
  have hw : weight C x y = 1 := if_pos (Or.inl he)
  rw [hw] at h
  omega

/-- Any primal path joining the endpoints of a crossed edge must
use a crossed edge. This includes paths using the added diagonals. -/
theorem crossing_separates (hv : V ⊆ grid n) (hc : C ⊆ cut n V)
    (hs : SquareEven n C) (ht : TriangleEven V C) (he : (x,y) ∈ C) :
    ¬ linked (remaining V C) (grid n) x y := by
  intro h
  exact parity_crossing hv hc hs he (linked_value h (parity C)
    (fun _ hx _ hy he' => parity_remaining hc hs ht hx hy he'))

theorem cycle_disconnects (hv : V ⊆ grid n) (hc : C ⊆ cut n V) (hC : C.Nonempty)
    (hs : SquareEven n C) (ht : TriangleEven V C) :
    ¬island (remaining V C) (grid n) := by
  obtain ⟨⟨x,y⟩,he⟩ := hC
  obtain ⟨hx,hy,_⟩ := mem_cut.mp (hc he)
  exact fun h => crossing_separates hv hc hs ht he
    (h.2 x (hv hx) y (mem_sdiff.mp hy).1)

/-- These parity hypotheses hold for a dual simple cycle, including the
case of parallel edges or a visit to the exterior face. -/
theorem cycle_eq_cut (hv : V ⊆ grid n) (hi : island touch V) (ho : island side (grid n \ V))
    (hc : C ⊆ cut n V) (hC : C.Nonempty) (hs : SquareEven n C) (ht : TriangleEven V C) :
    C = cut n V := by
  apply Subset.antisymm hc
  by_contra h
  exact cycle_disconnects hv hc hC hs ht (cut_minimal hv hi ho ⟨hc,h⟩)

end
end Paper.RouteBond
