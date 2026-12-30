import Paper.ContourSplitDefs

/-!
# Local boundary data for the contour count

Each pair records a directed first edge from a boundary vertex. The
classification is symmetric, so the direction and root of a contour can
be chosen after the classification. The two initial vertices may coincide.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open FinalLayer (Point)
open Paper.ContourSplit

structure Chart (W : Finset Point) (A P J : ℕ) where
  roots : Finset Vertex
  F : Finset Vertex
  pairs : Finset (Vertex × Vertex)
  bad : ℕ → Finset (Vertex × Vertex)
  axis : Vertex → Bool
  roots_card : roots.card ≤ A
  F_card : F.card ≤ P
  pairs_card : pairs.card ≤ P
  bad_card : ∀ k, (bad k).card ≤ 2*J*(1+k)
  root_mem : ∀ v, interior W v → v ∈ roots
  pair_mem : ∀ u v, ¬interior W u → s(u,v) ∈ internal W → (u,v) ∈ pairs
  classify : ∀ k ≤ 56, ∀ u x v y, (u,x) ∈ pairs → (v,y) ∈ pairs →
    (u.1-v.1).natAbs ≤ k → (u.2-v.2).natAbs ≤ k →
    ((u,x) ∈ bad k ∧ (v,y) ∈ bad k) ∨
    (u ∈ F ∧ v ∈ F ∧ axis u = axis v ∧
      ((axis u = false ∧ u.2 = v.2 ∧ x.1 = u.1 ∧ y.1 = v.1) ∨
       (axis u = true ∧ u.1 = v.1 ∧ x.2 = u.2 ∧ y.2 = v.2)) ∧ straight W u v)

end Paper.ContourShape
