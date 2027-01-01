import Paper.DepthCountPaths

/-!
# The five contour classes used by the pressure estimate in S11

The physical argument only needs to give a cover. There is no need to
prove that two possible contour descriptions are distinct. The short
walk counts use the integer threshold of `DepthCount.Walk`.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Paper.DepthCount.Walk

/-- Counting input for one slice. The parameters `A`, `P` and `J` bound
the number of interior roots, the perimeter and the number of turns.
The classes are short and long loops, ordinary short and long arcs,
and the exceptional arcs near turns. -/
def Counts {α : Type*} [DecidableEq α] (len : α → ℕ) (S : Finset α)
    (c : ℕ) (A P J : ℝ) : Prop :=
  ∃ a b u v e : Finset α, S ⊆ a ∪ b ∪ u ∪ v ∪ e ∧
    (∀ i ∈ a, 22 ≤ len i ∧ len i ≤ 104 ∧ Even (len i)) ∧
    (∀ i ∈ b, 106 ≤ len i ∧ Even (len i)) ∧
    (∀ i ∈ u, 11 ≤ len i ∧ len i ≤ 56) ∧
    (∀ i ∈ v, 57 ≤ len i) ∧
    (∀ i ∈ e, 1 ≤ len i) ∧
    ∀ m : ℕ,
      ((a.filter fun i => len i = m).card : ℝ) * m ≤ 2 * A * loopCount c m ∧
      ((b.filter fun i => len i = m).card : ℝ) * 2 * m ≤ 4 * A * (214/100)^m ∧
      ((u.filter fun i => len i = m).card : ℝ) ≤ P * maxArcCount c m ∧
      ((v.filter fun i => len i = m).card : ℝ) * 2 ≤ P * (214/100)^m ∧
      ((e.filter fun i => len i = m).card : ℝ) ≤ J * (1 + m) * (214/100)^m

end Paper.ContourPressure
