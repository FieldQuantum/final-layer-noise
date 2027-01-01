import Paper.RouteBondPrimal
import Paper.RouteCycleDefs

/-!
# SM 1361–1368. Geometry of the diagonal augmentation

An elementary cell is indexed by its coordinatewise minimum. If its
inside corners are exactly one opposite pair, their diagonal splits the
cell into two triangles. The outside corner of each triangle uniquely
identifies it. An unsplit cell has a single square face. These are finite
combinatorial faces of the straight grid drawing, with one extra exterior
face for the free boundary.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

abbrev Edge := Point × Point
abbrev Face := Option (Point × Option Point)

def cell (n : ℕ) (p : Point) : Prop := p.1+1 < n ∧ p.2+1 < n

def corner (p x : Point) : Prop :=
  p.1 ≤ x.1 ∧ x.1 ≤ p.1+1 ∧ p.2 ≤ x.2 ∧ x.2 ≤ p.2+1

def base (x y : Point) : Point := (min x.1 y.1,min x.2 y.2)

def elbow (x y : Point) : Point := (x.1,y.2)

def divided (V : Finset Point) (p : Point) : Prop :=
  ∃ x y, diagonal V x y ∧ base x y = p

/-- The two tags of a split cell are its outside corners. A square
has no corner tag. The exterior is the distinguished value none. -/
def valid (n : ℕ) (V : Finset Point) : Face → Prop
  | none => True
  | some (p,none) => cell n p ∧ ¬divided V p
  | some (p,some z) => cell n p ∧ divided V p ∧ corner p z ∧ z ∉ V

def vertex (V : Finset Point) (p : Point) (tag : Option Point) (x : Point) : Prop :=
  corner p x ∧ (tag = none ∨ x ∈ V ∨ tag = some x)

variable {n : ℕ} {V : Finset Point} {p x y u v : Point}

theorem corner_grid (hc : cell n p) (hx : corner p x) : x ∈ grid n := by
  rw [grid_mem]
  unfold cell at hc
  unfold corner at hx
  omega

theorem corner_touch (hx : corner p x) (hy : corner p y) : touch x y := by
  unfold corner at hx hy
  unfold touch
  omega

theorem base_comm (x y : Point) : base x y = base y x := by simp [base,min_comm]

theorem diagonal_cell (hv : V ⊆ grid n) (h : diagonal V x y) : cell n (base x y) := by
  have hx := grid_mem.mp (hv h.2.1)
  have hy := grid_mem.mp (hv h.2.2.1)
  obtain ⟨h₁,h₂⟩ := diagonal_ne h
  simp only [cell,base]
  omega

/-- The four corners can be described without choosing which diagonal
points downwards in the drawing. -/
theorem corners (h : diagonal V x y) (z : Point) :
    corner (base x y) z ↔ z = x ∨ z = y ∨ z = elbow x y ∨ z = elbow y x := by
  obtain ⟨h₁,h₂⟩ := diagonal_ne h
  have ht := h.1
  unfold touch at ht
  have hrow : min x.1 y.1 ≤ z.1 ∧ z.1 ≤ min x.1 y.1+1 ↔ z.1 = x.1 ∨ z.1 = y.1 := by omega
  have hcol : min x.2 y.2 ≤ z.2 ∧ z.2 ≤ min x.2 y.2+1 ↔ z.2 = x.2 ∨ z.2 = y.2 := by omega
  simp only [corner,base,elbow,Prod.ext_iff]
  rw [← and_assoc,hrow,hcol]
  tauto

theorem diagonal_divides (h : diagonal V x y) : divided V (base x y) := ⟨x,y,h,rfl⟩

theorem inside_corners (h : diagonal V x y) {z : Point} (hz : corner (base x y) z) :
    z ∈ V ↔ z = x ∨ z = y := by
  constructor
  · intro hm
    rcases (corners h z).mp hz with he|he|rfl|rfl
    · exact .inl he
    · exact .inr he
    · exact (h.2.2.2.1 hm).elim
    · exact (h.2.2.2.2 hm).elim
  · rintro (rfl|rfl)
    · exact h.2.1
    · exact h.2.2.1

theorem outside_corners (h : diagonal V x y) {z : Point} (hz : corner (base x y) z) :
    z ∉ V ↔ z = elbow x y ∨ z = elbow y x := by
  constructor
  · intro hm
    rcases (corners h z).mp hz with rfl|rfl|he|he
    · exact (hm h.2.1).elim
    · exact (hm h.2.2.1).elim
    · exact .inl he
    · exact .inr he
  · rintro (rfl|rfl)
    · exact h.2.2.2.1
    · exact h.2.2.2.2

/-- At most one undirected added diagonal can lie in a given cell. -/
theorem diagonal_unique (h : diagonal V x y) (h' : diagonal V u v)
    (he : base x y = base u v) : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hu : corner (base x y) u := he ▸ (corners h' u).mpr (.inl rfl)
  have hv : corner (base x y) v := he ▸ (corners h' v).mpr (.inr (.inl rfl))
  have hne : u ≠ v := fun e => (diagonal_ne h').1 (congrArg Prod.fst e)
  rcases (inside_corners h hu).mp h'.2.1 with hu|hu <;>
    rcases (inside_corners h hv).mp h'.2.2.1 with hv|hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact .inl ⟨hu,hv⟩
  · exact .inr ⟨hu,hv⟩
  · exact (hne (hu.trans hv.symm)).elim

theorem triangle_vertices (h : diagonal V x y) (z : Point) :
    vertex V (base x y) (some (elbow x y)) z ↔ z = x ∨ z = y ∨ z = elbow x y := by
  constructor
  · rintro ⟨hz,hh⟩
    simp only [reduceCtorEq,false_or,Option.some.injEq,inside_corners h hz] at hh
    rcases hh with (he|he)|he
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr he.symm)
  · rintro (rfl|rfl|rfl)
    · exact ⟨(corners h _).mpr (.inl rfl),.inr (.inl h.2.1)⟩
    · exact ⟨(corners h _).mpr (.inr (.inl rfl)),.inr (.inl h.2.2.1)⟩
    · exact ⟨(corners h _).mpr (.inr (.inr (.inl rfl))),.inr (.inr rfl)⟩

/-- On either side of a new diagonal the two old edges join its
endpoints to the specified outside vertex. -/
theorem triangle_sides (h : diagonal V x y) : side x (elbow x y) ∧ side (elbow x y) y := by
  have hx := (corners h x).mpr (.inl rfl)
  have hy := (corners h y).mpr (.inr (.inl rfl))
  have hz := (corners h (elbow x y)).mpr (.inr (.inr (.inl rfl)))
  exact ⟨⟨corner_touch hx hz,.inl rfl⟩,⟨corner_touch hz hy,.inr rfl⟩⟩

theorem divided_faces (hv : V ⊆ grid n) (h : diagonal V x y) (tag : Option Point) :
    valid n V (some (base x y,tag)) ↔
      tag = some (elbow x y) ∨ tag = some (elbow y x) := by
  cases tag with
  | none => simp [valid,diagonal_divides h]
  | some z =>
    simp only [valid,diagonal_cell hv h,diagonal_divides h,true_and,Option.some.injEq]
    constructor
    · exact fun ht => (outside_corners h ht.1).mp ht.2
    · rintro (rfl|rfl)
      · exact ⟨(corners h _).mpr (.inr (.inr (.inl rfl))),h.2.2.2.1⟩
      · exact ⟨(corners h _).mpr (.inr (.inr (.inr rfl))),h.2.2.2.2⟩

theorem square_face (hc : cell n p) (hd : ¬divided V p) (tag : Option Point) :
    valid n V (some (p,tag)) ↔ tag = none := by
  cases tag <;> simp [valid,hc,hd]

end
end Paper.RouteDual
