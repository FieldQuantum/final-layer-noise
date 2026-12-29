import Unconditional.Rectangles
import FinalLayer.Restriction

/-! Derive the endpoint estimate and its second-moment representation.
Conditioning enters as equality of the L¹ norms before and after
disintegration, including arbitrary correlated exterior records. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section


variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}

/-- Only the unconditioned L¹ identity and the restricted sum of
squared coefficients are needed. The endpoint, the extra projections
and Parseval are all accounted for here. -/
theorem projection_of_conditioning {A J : Type} [MeasurableSpace A]
    [DecidableEq J] [Fintype J] {μ : Measure A} [IsProbabilityMeasure μ]
    {b : A → Finset J → ℝ} {C r : ℕ} {loss : ℝ} {g : Ω → ℝ} {i j : I}
    (h : FlipLaw ν m) (hc : FlipLaw μ b)
    (xs : List (Finset I × Bool)) (hx : xs.length ≤ C)
    (hi : Integrable g ν) (hg : corner (cellTests m xs) i j g)
    (disintegrate : avgNorm ν m = avgNorm μ b)
    (second : ProjectedMoment r loss (∑ S, ∫ u, (b u S)^2 ∂μ)) :
    LocalProjection ν g C r loss := by
  obtain ⟨ht,hle⟩ := cell_bound h xs
  refine LocalProjection.records μ (series b) hi (stat_int (flip_stat hc))
    (stat_int (series_sq_stat hc)) ?_ ?_
  · apply (corner_norm ht hi hg).trans
    rw [disintegrate] at hle
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hle.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hx) (integral_nonneg fun _ => abs_nonneg _))
  rw [flip_parseval hc]
  exact second

end
end FinalLayer.Repaired
