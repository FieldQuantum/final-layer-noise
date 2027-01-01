import Paper.DepthProofShells
import FinalLayer.CellFilters

/-! The single-copy hypothesis in the explicit-depth shell argument. -/
set_option autoImplicit false
namespace Paper.ShellJoint

open Finset Real MeasureTheory FinalLayer
open scoped Classical
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

/-- SM S11 one-copy inequality. In particular the empty choice constrains
the norm of the unfiltered Walsh density. Each miss is at the center or at
an adjacent center. -/
def OneCopy (ν : Measure Ω) (m : Ω → Finset I → ℝ)
    (N : ℕ) (Q : Point → ℕ → Finset I) (x : ℝ) : Prop :=
  ∀ (V : Finset Point), V ⊆ grid N →
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w) →
    ∀ (A : Point → Finset ℕ), (∀ v ∈ V, A v ⊆ Icc 1 6000) →
    ∀ (Z : Point → Finset I),
    (∀ v ∈ V, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a) →
    avgNorm ν (scaleCoeff m (fun S =>
      if ∀ v ∈ V, (∀ a ∈ A v, ¬Disjoint (Q v a) S) ∧ Disjoint (Z v) S then 1 else 0)) ≤
      ∏ v ∈ V, exp (x/2 * (2200 - 15*((A v).card : ℝ)))

end
end Paper.ShellJoint
