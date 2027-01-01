import Paper.DepthGeometryIntervals
import Paper.DepthGeometryCycle
import Paper.ContourShapeDefs

/-!
# The contour slice hypotheses hold at every layer of the recorded region
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


theorem contour_slice {L N K d ℓ j : ℕ} {P : Partition L (N*K) ℓ} {v : Point}
    {σ : ℕ → Fin 4} {I : Finset Incidence} (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hℓ : 12*d ≤ 5*ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hI : I ⊆ incidences P v j) (t : ℕ) :
    Paper.ContourShape.Slice ℓ (region P v j) I (remaining σ d t) := by
  have hl : 0 < ℓ := by omega
  constructor
  · intro b
    have := hσ.remaining_bound d t b
    omega
  · intro b
    apply le_trans _ (region_wide P hl hK hv j b)
    simpa using Nat.mul_le_mul_right ℓ (show 1 ≤ K from hK)
  · intro i hi
    have := incidence_limits hl hK hv (hI hi)
    omega
  · intro i hi
    exact (incidence_width hl hK hv (hI hi)).1
  · intro i hi he
    exact (incidence_limits hl hK hv (hI hi)).1.resolve_left (ne_of_gt he)
  · intro i hi he
    exact (incidence_limits hl hK hv (hI hi)).2.resolve_left (ne_of_lt he)
  · intro i hi k hk
    exact incidence_separation hl hK hv (hI hi) (hI hk)


end

end Paper.DepthGeometry
