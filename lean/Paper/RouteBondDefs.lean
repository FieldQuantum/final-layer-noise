import FinalLayer.Boundary

/-!
# The augmented grid and selected cut edges

Each cut edge is recorded once, with its endpoint in the distinguished
region first. The indicator of a selected edge is independent of the order
in which the primal walk visits its endpoints.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer

noncomputable section

open scoped Classical in
def cut (n : ℕ) (V : Finset Point) : Finset (Point × Point) :=
  (V ×ˢ (grid n \ V)).filter fun e => side e.1 e.2

def weight (C : Finset (Point × Point)) (x y : Point) : ℕ :=
  if (x,y) ∈ C ∨ (y,x) ∈ C then 1 else 0

/-- The other corners of the unit square must both be outside. -/
def diagonal (V : Finset Point) (x y : Point) : Prop :=
  touch x y ∧ x ∈ V ∧ y ∈ V ∧ (x.1,y.2) ∉ V ∧ (y.1,x.2) ∉ V

def augmented (V : Finset Point) (x y : Point) : Prop :=
  (x ≠ y ∧ side x y) ∨ diagonal V x y

def remaining (V : Finset Point) (C : Finset (Point × Point)) (x y : Point) : Prop :=
  augmented V x y ∧ weight C x y = 0

def SquareEven (n : ℕ) (C : Finset (Point × Point)) : Prop :=
  ∀ i j : ℕ, i+1 < n → j+1 < n →
    Even (weight C (i,j) (i+1,j) + weight C (i+1,j) (i+1,j+1) +
      weight C (i+1,j+1) (i,j+1) + weight C (i,j+1) (i,j))

def TriangleEven (V : Finset Point) (C : Finset (Point × Point)) : Prop :=
  ∀ x y : Point, diagonal V x y → Even (weight C x (x.1,y.2) + weight C (x.1,y.2) y)

variable {V : Finset Point} {n : ℕ} {x y : Point}

theorem mem_cut : (x,y) ∈ cut n V ↔ x ∈ V ∧ y ∈ grid n \ V ∧ side x y := by
  classical
  simp only [cut, mem_filter, mem_product, and_assoc]

theorem weight_comm (C : Finset (Point × Point)) (x y : Point) :
    weight C x y = weight C y x := by
  simp only [weight, or_comm]

end
end Paper.RouteBond
