import Paper.BlockOrder
import Paper.SingleSiteConcrete

/-!
# Block-order prediction shifts

As for the sliding-window shift, lost targets contribute zero. The value
averages the spin shift before conversion to binary total variation.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.BlockOrder Paper.SingleSiteConcrete
noncomputable section

/-- Average over circuits and independent losses of the block-order shift at i. -/
def blockCost (L d w : ℕ) (γ : ℝ) (i : Site L) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    (if i ∈ univ \ S then
      meanResidual L d (blockWindow (univ \ S) d w i)
        ((univ \ S) ∩ oldRegion L d w (blockOf L d i).1) i
    else 0)

end
end Paper.BandChain
