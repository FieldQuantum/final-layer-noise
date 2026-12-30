import Paper.DepthGeometryCut

/-! Geometry of the active slice in S11. The hypotheses concern the cell
intervals before enlargement. Adjacent cells may touch. -/

set_option autoImplicit false
namespace Paper.ContourShape
open Finset FinalLayer Paper.DepthGeometry

/-- The margin 128 suffices for a two-sided neighbourhood of a short arc
of length at most 56. -/
structure Slice (ℓ : ℕ) (V : Box) (I : Finset Incidence) (a : Bool → ℕ) : Prop where
  deep : ∀ b, 2*a b + 128 ≤ ℓ
  wide : ∀ b, ℓ ≤ (V.axis b).card
  inside : ∀ i ∈ I, V.lo (!i.face.normal) ≤ i.lo ∧ i.hi ≤ V.hi (!i.face.normal)
  length : ∀ i ∈ I, i.lo + ℓ ≤ i.hi + 1
  leftGap : ∀ i ∈ I, V.lo (!i.face.normal) < i.lo → V.lo (!i.face.normal) + ℓ ≤ i.lo
  rightGap : ∀ i ∈ I, i.hi < V.hi (!i.face.normal) → i.hi + ℓ ≤ V.hi (!i.face.normal)
  separation : ∀ i ∈ I, ∀ j ∈ I, i.face = j.face →
    i.hi+1 < j.lo → i.hi+ℓ+1 ≤ j.lo

end Paper.ContourShape
