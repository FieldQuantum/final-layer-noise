import Paper.GroupOrderGrid
import Paper.ShellCutCircuit
import FinalLayer.LocalPair

/-! The grouped two-site estimate needed by the band proof for a cyclic schedule.
The measured domain and the family of unread groups are deterministic here. -/
set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real FinalLayer Paper.Circuit Paper.GroupOrder
noncomputable section

variable {L N D : ℕ}

/-- The estimate is valid for either coordinate. It does not require that
the labels of the unread groups be independent of the measured domain. -/
def PairEstimate (σ : ℕ → Fin 4) (P : Partition L N D) (d : ℕ) : Prop :=
  ∀ (S : Finset (Site L)) (i j : ↥S) (R : ℕ),
    spanAtLeast (blockOf P i.val) (blockOf P j.val) R →
    ∀ A : Labels, A ⊆ grid N → (∀ a ∈ S, blockOf P a ∉ A) →
    ∀ coord : Point → ℕ, (coord = Prod.fst ∨ coord = Prod.snd) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → coord a ≠ coord b) →
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-(A.card:ℝ)))

end
end Paper.GroupCost
