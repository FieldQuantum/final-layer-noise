import FinalLayer.Collision
import Unconditional.SwapLabels

/-! Forward collision mass. The entropy estimate follows from the tangent inequality for exp, allowing zero coefficients and avoiding a logarithm of the mass. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

theorem collision_step {V roots : Finset Point} {E : Finset Edge}
    (h : spans V E roots) {a : Finset Point → ℝ}
    {α z t b Z : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (ha : ∀ i ∈ V.powerset, 0 ≤ a i ∧ a i ≤ 1)
    (hz : (∑ i ∈ V.powerset, a i) ≤ exp z)
    (hstep : Z ≤ exp b * ∑ i ∈ V.powerset, a i * exp (α * (-t*(badEdges E i).card))) :
    Z ≤ exp ((1-α)*z + (b + α*(roots.card + (E.card:ℝ)*exp (-t)))) := by
  apply hstep.trans
  have hh := mass_interpolation V.powerset a _ hα hα' ha hz (coloring_partition h t)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos b).le).trans
  rw [← exp_add]
  exact le_of_eq (by congr 1;ring)

end
end FinalLayer.Repaired
