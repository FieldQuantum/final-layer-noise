import FinalLayer.Separation

/-! Shell tests in SM S11. Both tests depend only on the union of supports. -/
set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset
noncomputable section
open scoped Classical

variable {I : Type*} [DecidableEq I]

/-- A hit on each of the 6,000 shells. -/
def active (N : ℕ) (Q : Point → ℕ → Finset I) (U : Finset I) : Finset Point :=
  (grid N).filter fun v => ∀ a ∈ Icc 1 6000, ¬Disjoint (Q v a) U

/-- An active block with an inactive side neighbor. -/
def defects (N : ℕ) (Q : Point → ℕ → Finset I) (U : Finset I) : Finset Point :=
  (active N Q U).filter fun v => ∃ w ∈ grid N, side v w ∧ w ∉ active N Q U

end
end Paper.DepthProof
