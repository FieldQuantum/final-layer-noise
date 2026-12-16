import FinalLayer.CellFilters

/-! Derive the endpoint estimate and its second-moment representation.
Conditioning enters as equality of the L¹ norms before and after
disintegration, including arbitrary correlated exterior records. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}

def switchBit (m : Ω → Finset I → ℝ) (i : I) := scaleCoeff m (walshSign i)

def corner (m : Ω → Finset I → ℝ) (i j : I) (g : Ω → ℝ) :=
  ∀ u, g u = series m u ∨ g u = series (switchBit m i) u ∨
    g u = series (switchBit m j) u ∨ g u = series (switchBit (switchBit m i) j) u

theorem corner_norm (h : FlipLaw ν m) {i j : I} {g : Ω → ℝ}
    (hi : Integrable g ν) (hc : corner m i j g) :
    (∫ u, |g u| ∂ν) ≤ 4 * avgNorm ν m := by
  have h₁ := flip_scaled h (walshSign i)
  have h₂ := flip_scaled h (walshSign j)
  have h₃ := flip_scaled h₁ (walshSign j)
  have ha := (stat_int (ν := ν) (flip_stat h)).abs
  have hb := (stat_int (ν := ν) (flip_stat h₁)).abs
  have hd := (stat_int (ν := ν) (flip_stat h₂)).abs
  have he := (stat_int (ν := ν) (flip_stat h₃)).abs
  apply le_trans (integral_mono hi.abs ((ha.add hb).add (hd.add he)) ?_)
  · rw [integral_add' (ha.add hb) (hd.add he),integral_add' ha hb,integral_add' hd he]
    change avgNorm ν m + avgNorm ν (scaleCoeff m (walshSign i)) +
      (avgNorm ν (scaleCoeff m (walshSign j)) +
        avgNorm ν (scaleCoeff (scaleCoeff m (walshSign i)) (walshSign j))) ≤ _
    rw [sign_norm h₁ j,sign_norm h i,sign_norm h j]
    exact le_of_eq (by ring)
  intro u
  simp only [Pi.add_apply]
  have hh {a b c d y : ℝ} (hy : y = a ∨ y = b ∨ y = c ∨ y = d) :
      |y| ≤ |a| + |b| + (|c| + |d|) := by
    rcases hy with eq|eq|eq|eq <;> rw [eq] <;> linarith [abs_nonneg a,abs_nonneg b,
      abs_nonneg c,abs_nonneg d]
  exact hh (hc u)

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
end FinalLayer
