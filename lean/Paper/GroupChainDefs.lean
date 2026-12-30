import Paper.GroupOrder
import Paper.CycleCircuitCost

/-!
# Block-order spin shifts on a grouped partition under a general schedule

The old region includes the lost sites. Its intersection with the retained
mask is the set of actual reveals. A lost target contributes zero.
-/

set_option autoImplicit false
namespace Paper.GroupChain
open Finset FinalLayer Paper.Circuit Paper.GroupOrder Paper.CycleCircuit
noncomputable section

variable {L N D : ℕ}

/-- Average over the circuit law and independent masks of the retained
block-order shift. The partition may use unequal intervals. -/
def blockCost (σ : ℕ → Fin 4) (P : Partition L N D) (d w : ℕ) (γ : ℝ) (i : Site L) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    (if i ∈ univ \ S then
      meanResidual σ L d (blockWindow (univ \ S) P w i)
        ((univ \ S) ∩ oldRegion P w (blockOf P i).1) i
    else 0)

end
end Paper.GroupChain
