import Paper.RouteDualGeometry

/-!
# Straight-line drawing of the augmented primal grid

The coordinates of an interior point of an edge determine whether
each coordinate is constant or varies across a given open unit interval.
Two different edge interiors can therefore meet only on the opposite
diagonals of the same square. The augmentation never selects both.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer
open Paper.RouteDual (base diagonal_unique)

noncomputable section

variable {n : ℕ} {V : Finset Point} {a b x y z : Point} {t u : ℝ}

/-- Lattice vertices and the straight segment joining two of them. -/
def vertex (x : Point) : ℝ × ℝ := (x.1, x.2)

def coordSegment (i j : ℕ) (t : ℝ) := (1-t)*i + t*j

def segment (x y : Point) (t : ℝ) : ℝ × ℝ :=
  (coordSegment x.1 y.1 t, coordSegment x.2 y.2 t)

theorem vertex_injective : Function.Injective vertex := by
  intro a b h
  simp only [vertex,Prod.mk.injEq,Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem segment_ends (x y : Point) :
    segment x y 0 = vertex x ∧ segment x y 1 = vertex y := by
  simp [segment,vertex,coordSegment]

theorem segment_reverse (x y : Point) (t : ℝ) :
    segment y x (1-t) = segment x y t := by
  unfold segment coordSegment
  apply Prod.ext <;> dsimp <;> ring

theorem segment_continuous (x y : Point) : Continuous (segment x y) := by
  unfold segment coordSegment
  fun_prop

private theorem coord_injective {i j : ℕ} (hne : i ≠ j) :
    Function.Injective (coordSegment i j) := by
  intro t u he
  have h : (t-u)*((j:ℝ)-i) = 0 := by
    unfold coordSegment at he
    linarith only [he]
  have h' : (j:ℝ) ≠ i := by exact_mod_cast hne.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h'))

theorem edge_info (h : augmented V x y) : x ≠ y ∧ touch x y := by
  rcases h with ⟨hn,ht⟩ | h
  · exact ⟨hn,ht.1⟩
  exact ⟨fun he => (diagonal_ne h).1 (congrArg Prod.fst he),h.1⟩

theorem segment_injective (h : augmented V x y) : Function.Injective (segment x y) := by
  intro t u he
  by_cases hx : x.1 = y.1
  · have h' : x.2 ≠ y.2 := fun h' => (edge_info h).1 (Prod.ext hx h')
    exact coord_injective h' (congrArg Prod.snd he)
  exact coord_injective hx (congrArg Prod.fst he)

theorem fixed_coord (i : ℕ) (t : ℝ) : coordSegment i i t = i := by
  unfold coordSegment
  ring

private theorem open_coord {i j : ℕ} (h₁ : i ≤ j+1) (h₂ : j ≤ i+1)
    (h : i ≠ j) (ht : 0 < t) (ht' : t < 1) :
    (min i j : ℕ) < coordSegment i j t ∧ coordSegment i j t < (min i j : ℕ)+1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le, show j = i+1 by omega]
    unfold coordSegment
    push_cast
    constructor <;> linarith
  rw [min_eq_right h.le, show i = j+1 by omega]
  unfold coordSegment
  push_cast
  constructor <;> linarith

private theorem nonintegral {i j k : ℕ} (h₁ : i ≤ j+1) (h₂ : j ≤ i+1)
    (h : i ≠ j) (ht : 0 < t) (ht' : t < 1) : coordSegment i j t ≠ k := by
  intro he
  have hi := open_coord h₁ h₂ h ht ht'
  rw [he] at hi
  have ha : min i j < k := by exact_mod_cast hi.1
  have hb : k < min i j + 1 := by exact_mod_cast hi.2
  omega

/-- Every point of an added edge other than its endpoints lies strictly
inside its own elementary square. -/
theorem diagonal_interior (hd : diagonal V x y) (ht : 0 < t) (ht' : t < 1) :
    let p := base x y
    p.1 < (segment x y t).1 ∧ (segment x y t).1 < p.1+1 ∧
    p.2 < (segment x y t).2 ∧ (segment x y t).2 < p.2+1 := by
  have h₁ := open_coord hd.1.1 hd.1.2.1 (diagonal_ne hd).1 ht ht'
  have h₂ := open_coord hd.1.2.2.1 hd.1.2.2.2 (diagonal_ne hd).2 ht ht'
  exact ⟨h₁.1,h₁.2,h₂⟩

/-- No primal vertex lies in the interior of a primal edge. -/
theorem interior_avoids_vertices (h : augmented V x y) (ht : 0 < t) (ht' : t < 1) (z : Point) :
    segment x y t ≠ vertex z := by
  intro he
  obtain ⟨hn,hs⟩ := edge_info h
  by_cases hx : x.1 = y.1
  · have h' : x.2 ≠ y.2 := fun h' => hn (Prod.ext hx h')
    exact nonintegral (k := z.2) hs.2.2.1 hs.2.2.2 h' ht ht' (congrArg Prod.snd he)
  exact nonintegral (k := z.1) hs.1 hs.2.1 hx ht ht' (congrArg Prod.fst he)

private theorem coord_match {i j k l : ℕ}
    (h₁ : i ≤ j+1) (h₂ : j ≤ i+1) (h₃ : k ≤ l+1) (h₄ : l ≤ k+1)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 < u) (hu' : u < 1)
    (he : coordSegment i j t = coordSegment k l u) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_cases h : i = j
  · subst j
    rw [fixed_coord] at he
    have h' : k = l := by
      by_contra h'
      exact nonintegral h₃ h₄ h' hu hu' he.symm
    subst l
    rw [fixed_coord,Nat.cast_inj] at he
    exact Or.inl ⟨he,he⟩
  by_cases h' : k = l
  · subst l
    rw [fixed_coord] at he
    exact False.elim (nonintegral h₁ h₂ h ht ht' he)
  have hi := open_coord h₁ h₂ h ht ht'
  have hk := open_coord h₃ h₄ h' hu hu'
  rw [he] at hi
  have ha : min i j < min k l+1 := by exact_mod_cast hi.1.trans hk.2
  have hb : min k l < min i j+1 := by exact_mod_cast hk.1.trans hi.2
  omega

/-- Distinct undirected edges have disjoint relative interiors in the
straight-line drawing. The only diagonal ambiguity is resolved by
the one-diagonal rule for a divided cell. -/
theorem interior_edge_unique (h : augmented V x y) (h' : augmented V a b)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 < u) (hu' : u < 1)
    (he : segment x y t = segment a b u) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have s := (edge_info h).2
  have r := (edge_info h').2
  have h₁ := coord_match s.1 s.2.1 r.1 r.2.1 ht ht' hu hu' (congrArg Prod.fst he)
  have h₂ := coord_match s.2.2.1 s.2.2.2 r.2.2.1 r.2.2.2 ht ht' hu hu' (congrArg Prod.snd he)
  rcases h with ⟨_,_,hs⟩ | hd
  · simp only [Prod.ext_iff]
    omega
  rcases h' with ⟨_,_,hr⟩ | hd'
  · have := diagonal_ne hd
    omega
  refine diagonal_unique hd hd' ?_
  simp only [base,Prod.mk.injEq]
  omega

end
end Paper.RouteBond
