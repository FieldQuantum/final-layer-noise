import FinalLayer.Boxes

/-!
# Rectangular lattice geometry for the depth-550 estimate

Edges in a horizontal line have a fixed first coordinate (`b = true`).
Edges in a vertical line have a fixed second coordinate (`b = false`).
We count each undirected edge once, orienting it in the direction of
increasing coordinate. Labels outside the current region have no effect.
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

@[simp] theorem coord_line (b : Bool) (i j : ℕ) : coord b (atLine b i j) = i := by
  cases b <;> rfl

@[simp] theorem coord_other (b : Bool) (i j : ℕ) : coord (!b) (atLine b i j) = j := by
  cases b <;> rfl

@[simp] theorem line_coord (b : Bool) (p : Point) :
    atLine b (coord b p) (coord (!b) p) = p := by
  cases b <;> rfl

theorem line_swap (b : Bool) (i j : ℕ) :
    atLine b i j = atLine (!b) j i := by
  cases b <;> rfl

/-- Positive unit step along a line of fixed coordinate `b`. -/
def inc (b : Bool) (p : Point) : Point :=
  atLine b (coord b p) (coord (!b) p + 1)

@[simp] theorem inc_line (b : Bool) (i j : ℕ) :
    inc b (atLine b i j) = atLine b i (j + 1) := by
  simp [inc]

@[simp] theorem coord_inc (b : Bool) (p : Point) :
    coord b (inc b p) = coord b p := by
  simp [inc]

@[simp] theorem coord_inc_other (b : Bool) (p : Point) :
    coord (!b) (inc b p) = coord (!b) p + 1 := by
  simp [inc]

theorem inc_ne (b : Bool) (p : Point) : inc b p ≠ inc (!b) p := by
  intro h
  have he := congrArg (coord (!b)) h
  simp at he

/-- All internal nearest-neighbor edges, with one orientation each. -/
def gridEdges (V : Finset Point) : Finset Edge :=
  (V ×ˢ V).filter fun e => e.2 = inc true e.1 ∨ e.2 = inc false e.1

theorem mem_gridEdges {p q : Point} {V : Finset Point} :
    (p,q) ∈ gridEdges V ↔ p ∈ V ∧ q ∈ V ∧ ∃ b, q = inc b p := by
  simp only [gridEdges, mem_filter, mem_product, Bool.exists_bool]
  tauto

/-- Total number of internal unequal edges in a slice. -/
def disagreements (V S : Finset Point) : ℕ := (badEdges (gridEdges V) S).card

/-- Unequal edges at fixed orientation. -/
def cuts (V S : Finset Point) (b : Bool) : Finset Edge :=
  (badEdges (gridEdges V) S).filter fun e => e.2 = inc b e.1

theorem mem_cuts {V S : Finset Point} {p q : Point} {b : Bool} :
    (p,q) ∈ cuts V S b ↔
    p ∈ V ∧ q ∈ V ∧ q = inc b p ∧ ¬ (p ∈ S ↔ q ∈ S) := by
  simp only [cuts, badEdges, mem_filter, mem_gridEdges]
  exact ⟨fun ⟨⟨⟨hp,hq,_⟩,hne⟩,h⟩ => ⟨hp,hq,h,hne⟩,
    fun ⟨hp,hq,h,hne⟩ => ⟨⟨⟨hp,hq,b,h⟩,hne⟩,h⟩⟩

theorem cuts_mono {V W : Finset Point} (h : V ⊆ W) (S : Finset Point) (b : Bool) :
    cuts V S b ⊆ cuts W S b := by
  rintro ⟨p,q⟩ he
  obtain ⟨hp,hq,hi,hne⟩ := mem_cuts.mp he
  exact mem_cuts.mpr ⟨h hp,h hq,hi,hne⟩

theorem bad_mono {V W : Finset Point} (h : V ⊆ W) (S : Finset Point) :
    badEdges (gridEdges V) S ⊆ badEdges (gridEdges W) S := by
  rintro ⟨p,q⟩ he
  obtain ⟨hpq,hne⟩ := mem_filter.mp he
  obtain ⟨hp,hq,hi⟩ := mem_gridEdges.mp hpq
  exact mem_filter.mpr ⟨mem_gridEdges.mpr ⟨h hp,h hq,hi⟩,hne⟩

theorem cuts_disjoint (V S : Finset Point) (b : Bool) :
    Disjoint (cuts V S b) (cuts V S (!b)) := by
  apply disjoint_left.mpr
  rintro ⟨p,q⟩ he he'
  exact inc_ne b p ((mem_cuts.mp he).2.2.1.symm.trans (mem_cuts.mp he').2.2.1)

theorem cuts_union (V S : Finset Point) (b : Bool) :
    cuts V S b ∪ cuts V S (!b) = badEdges (gridEdges V) S := by
  ext e
  obtain ⟨p,q⟩ := e
  simp only [mem_union, mem_cuts, badEdges, mem_filter, mem_gridEdges, Bool.exists_bool]
  cases b <;> simp only [Bool.not_true, Bool.not_false] <;> tauto

theorem cuts_sum (V S : Finset Point) (b : Bool) :
    (cuts V S b).card + (cuts V S (!b)).card = disagreements V S := by
  rw [← card_union_of_disjoint (cuts_disjoint V S b), cuts_union]
  rfl

/-- Each mixed line is represented by at least one unequal edge. -/
def mixed (V S : Finset Point) (b : Bool) : Finset ℕ :=
  (cuts V S b).image fun e => coord b e.1

theorem mixed_le (V S : Finset Point) (b : Bool) :
    (mixed V S b).card ≤ (cuts V S b).card :=
  card_image_le

theorem mixed_sum (V S : Finset Point) (b : Bool) :
    (mixed V S b).card + (mixed V S (!b)).card ≤ disagreements V S :=
  (Nat.add_le_add (mixed_le V S b) (mixed_le V S (!b))).trans_eq (cuts_sum V S b)

theorem mixed_le_total (V S : Finset Point) (b : Bool) :
    (mixed V S b).card ≤ disagreements V S :=
  (Nat.le_add_right _ _).trans (mixed_sum V S b)

/-- Inclusive axis-aligned box, allowing empty intersections. -/
structure Box where
  lo : Bool → ℕ
  hi : Bool → ℕ

def Box.axis (B : Box) (b : Bool) : Finset ℕ := Icc (B.lo b) (B.hi b)

def Box.sites (B : Box) : Finset Point := B.axis true ×ˢ B.axis false

@[simp] theorem Box.mem_axis {B : Box} {b : Bool} {i : ℕ} :
    i ∈ B.axis b ↔ B.lo b ≤ i ∧ i ≤ B.hi b := mem_Icc

theorem Box.card_axis (B : Box) (b : Bool) :
    (B.axis b).card = B.hi b + 1 - B.lo b := Nat.card_Icc _ _

theorem Box.mem_sites {B : Box} {p : Point} :
    p ∈ B.sites ↔ ∀ b, coord b p ∈ B.axis b := by
  simp only [sites, mem_product, Bool.forall_bool, coord]
  simp [and_comm]

theorem Box.mem_line {B : Box} {b : Bool} {i j : ℕ} :
    atLine b i j ∈ B.sites ↔ i ∈ B.axis b ∧ j ∈ B.axis (!b) := by
  cases b <;> simp [sites, atLine, and_comm]

theorem Box.subset {B C : Box} (h : ∀ b, B.axis b ⊆ C.axis b) :
    B.sites ⊆ C.sites := fun _ hp => mem_sites.mpr fun b => h b (mem_sites.mp hp b)

theorem Box.card_sites (B : Box) :
    B.sites.card = (B.axis true).card * (B.axis false).card :=
  card_product _ _

end

end Paper.DepthGeometry
