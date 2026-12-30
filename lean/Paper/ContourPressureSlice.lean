import Paper.ContourSplitDefs
import Paper.DepthProofForward

/-!
# The S11 pressure inequality on an aligned slice

The exponential form also handles an empty label family.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthNumbers
open FinalLayer (Point)
open Paper.DepthGeometry (Aligned disagreements)

/-- Uniform pressure over all aligned nonnegative coefficient families
satisfying the reduced-purity inequalities on this slice. -/
def SlicePressure (W : Finset Point) (m : Fin 4) (x B ℓ : ℝ) : Prop :=
  ∀ {a : Finset Point → ℝ},
    (∀ S ∈ W.powerset, 0 ≤ a S) →
    (∀ S ∈ W.powerset, 0 < a S → Aligned W S m) →
    (∀ Y ∈ W.powerset, (∑ S ∈ W.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) →
    ∀ θ ∈ temperatures, (∑ S ∈ W.powerset,
      a S * exp (-((θ:ℝ)+shift x) * disagreements W S)) ≤
        exp ((pressure θ : ℝ) + 35/100 * B * ℓ)

end Paper.ContourPressure
