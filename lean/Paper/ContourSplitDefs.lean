import Paper.DepthGeometrySchedule
import Mathlib.Data.List.Chain
import Mathlib.Data.Sym.Sym2

/-!
# Unit cells, shared edges and physical contours

The coordinates of a site are the coordinates of the lower left corner of its
unit cell. Dual vertices and edges are unbounded so that a translated contour
can be considered without boundary conventions at coordinate zero.

An unoriented physical contour is a finite set of dual edges. Its list of
vertices is a witness, so a choice of root or orientation never contributes
another copy of that contour.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point badEdges)
open DepthGeometry (gridEdges Aligned)

noncomputable section

abbrev Vertex := ℤ × ℤ
abbrev Edge := Sym2 Vertex

def pos (p : Point) : Vertex := (p.1, p.2)

def cell (W : Finset Point) (v : Vertex) : Prop :=
  0 ≤ v.1 ∧ 0 ≤ v.2 ∧ (v.1.toNat, v.2.toNat) ∈ W

def interior (W : Finset Point) (v : Vertex) : Prop :=
  cell W v ∧ cell W (v.1 - 1, v.2) ∧ cell W (v.1 - 1, v.2 - 1) ∧ cell W (v.1, v.2 - 1)

def horizontal (x y : ℤ) : Edge := s((x, y), (x + 1, y))

def vertical (x y : ℤ) : Edge := s((x, y), (x, y + 1))

/-- The common face of two sites taken in the positive grid orientation. -/
def dual (e : FinalLayer.Edge) : Edge :=
  if e.1.1 = e.2.1 then horizontal e.2.1 e.2.2 else vertical e.2.1 e.2.2

def internal (W : Finset Point) : Finset Edge := (gridEdges W).image dual

def walls (W S : Finset Point) : Finset Edge := (badEdges (gridEdges W) S).image dual

/-- The missing closing segment lies on a coordinate line and crosses
no internal shared edge. This also includes the degenerate closed case. -/
def straight (W : Finset Point) (a b : Vertex) : Prop :=
  (a.2 = b.2 ∧ ∀ x : ℤ, min a.1 b.1 ≤ x → x < max a.1 b.1 →
    horizontal x a.2 ∉ internal W) ∨
  (a.1 = b.1 ∧ ∀ y : ℤ, min a.2 b.2 ≤ y → y < max a.2 b.2 →
    vertical a.1 y ∉ internal W)

def step (x y : Vertex) : Prop :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1

def pairs (l : List Vertex) : List (Vertex × Vertex) := l.zip l.tail

def edgeList (l : List Vertex) : List Edge := (pairs l).map fun p => s(p.1, p.2)

def start (l : List Vertex) : Vertex := l.headD (0, 0)

def finish (l : List Vertex) : Vertex := l.getLastD (0, 0)

/-- The translation by the first ordinate also accounts for a horizontal
closing segment. A vertical closing segment makes no contribution. -/
def area (l : List Vertex) : ℤ :=
  ((pairs l).map fun p => -(p.1.2 - (start l).2) * (p.2.1 - p.1.1)).sum

structure Trace (C : Finset Edge) (l : List Vertex) : Prop where
  two : 2 ≤ l.length
  chain : List.Chain' step l
  tail : l.tail.Nodup
  drop : l.dropLast.Nodup
  distinct : (edgeList l).Nodup
  support : (edgeList l).toFinset = C

structure Loop (W : Finset Point) (C : Finset Edge) (l : List Vertex) : Prop
    extends Trace C l where
  closed : finish l = start l
  inside : ∀ v ∈ l, interior W v
  shared : C ⊆ internal W

structure Arc (W : Finset Point) (C : Finset Edge) (l : List Vertex) : Prop
    extends Trace C l where
  first : ¬ interior W (start l)
  last : ¬ interior W (finish l)
  inside : ∀ v ∈ l.tail.dropLast, interior W v
  shared : C ⊆ internal W

def Contour (W : Finset Point) (C : Finset Edge) : Prop :=
  ∃ l, Loop W C l ∨ Arc W C l

/-- A certificate sufficient to remove a contour. Allowing any such certificate
only reduces the collection to be counted. -/
def Removable (W : Finset Point) (θ : ℝ) (C : Finset Edge) : Prop :=
  ∃ S ⊆ W, walls W S = C ∧ (S.card : ℝ) * Real.log 2 ≤ θ * C.card

open scoped Classical in
def catalogue (W : Finset Point) (m : Fin 4) (θ : ℝ) : Finset (Finset Edge) :=
  (internal W).powerset.filter fun C =>
    Contour W C ∧ (∃ S ⊆ W, Aligned W S m ∧ C ⊆ walls W S) ∧ ¬Removable W θ C

theorem Contour.shared {W : Finset Point} {C : Finset Edge} (h : Contour W C) :
    C ⊆ internal W := by
  obtain ⟨l, h | h⟩ := h
  · exact h.shared
  · exact h.shared

theorem mem_catalogue {W : Finset Point} {m : Fin 4} {θ : ℝ} {C : Finset Edge} :
    C ∈ catalogue W m θ ↔
      (∃ l, Loop W C l ∨ Arc W C l) ∧
      (∃ S ⊆ W, Aligned W S m ∧ C ⊆ walls W S) ∧ ¬Removable W θ C := by
  classical
  rw [catalogue, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨Contour.shared h.1, h⟩⟩

end

end Paper.ContourSplit
