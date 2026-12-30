import Paper.CycleCircuitCost
import Paper.GroupOrder
import Paper.BandClosure

/-! Grouped residual costs for an arbitrary matching schedule. -/
set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real FinalLayer Paper.Circuit Paper.GroupOrder
open Paper.CycleCircuit Paper.Sampler Paper.BandClosure
noncomputable section

variable {L N D : ℕ}

/-- The sliding contribution is zero on targets missing from the retained set. -/
def cost (σ : ℕ → Fin 4) (P : Partition L N D) (d w : ℕ) (γ : ℝ) (i : Site L) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    (if i ∈ univ \ S then
      meanResidual σ L d (retainedWindow (univ \ S) w i)
        (extendedWindow (univ \ S) P w i \ retainedWindow (univ \ S) w i) i
    else 0)


/-- An arbitrary collection of deleted groups in distinct complete past rows.
This is the whole-block leaf of the single-loss comparison. -/
def Deleted (σ : ℕ → Fin 4) (P : Partition L N D) (d : ℕ) (B lam v : ℝ) : Prop :=
  ∀ w : ℕ, 4*w ≤ L → 12*D ≤ L → sites L * exp (-lam/2*w) ≤ 1 →
    ∀ (T : Finset (Site L)) (i : Site L) (E : Labels), E ⊆ grid N →
      (∀ p ∈ E, p.1 ∈ pastRows P w (blockOf P i).1) →
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → a.1 ≠ b.1) →
      meanResidual σ L d (blockWindow T P w i)
        (oldRegion P w (blockOf P i).1 \ E.biUnion (blockSites P)) i ≤
        B * (sites L * exp (-lam*w) +
          v ^ (min w ((N - ((blockOf P i).1 + 1)) +
            (N - ((blockOf P i).2 + 1))) + E.card))

end
end Paper.GroupCost
