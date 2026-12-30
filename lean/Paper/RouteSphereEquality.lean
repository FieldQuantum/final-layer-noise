import Paper.RouteSphereChain

/-!
# S4. The sign mismatch probability and common sign

For independent draws the probability of opposite strict signs is
twice the product of the two sign masses. The chain forces this
probability to vanish. Positive mass of every open patch upgrades the
common sign to a pointwise conclusion for separately affine functions.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open MeasureTheory FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ}

theorem mismatch_mass {f : Cube m Sphere → ℝ} (hf : Measurable f) :
    (pairLaw m).real {p | f p.1 * f p.2 < 0} =
      2 * (axes law m).real {x | 0 < f x} * (axes law m).real {x | f x < 0} := by
  let P := {x | 0 < f x}
  let N := {x | f x < 0}
  have hP : MeasurableSet P := measurableSet_lt measurable_const hf
  have hN : MeasurableSet N := measurableSet_lt hf measurable_const
  have hE : {p : Pair m | f p.1 * f p.2 < 0} = (P ×ˢ N) ∪ (N ×ˢ P) := by
    ext p
    exact mul_neg_iff (a := f p.1) (b := f p.2)
  have hd : Disjoint (P ×ˢ N) (N ×ˢ P) := by
    refine Set.disjoint_left.mpr fun p hp hn => ?_
    exact lt_asymm (show 0 < f p.1 from hp.1) (show f p.1 < 0 from hn.1)
  have hfin (S T : Set (Cube m Sphere)) : pairLaw m (S ×ˢ T) ≠ ⊤ := by
    rw [pairLaw,Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [hE,measureReal_union hd (hN.prod hP) (hfin _ _) (hfin _ _),pairLaw,
    measureReal_prod_prod,measureReal_prod_prod]
  dsimp only [P,N]
  ring

variable {f : Cube (m+1) Sphere → ℝ}

theorem mismatch_zero (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f) :
    0 = (pairLaw (m+1)).real {p | f p.1 * f p.2 < 0} ∧
    (pairLaw (m+1)).real {p | f p.1 * f p.2 < 0} =
      2 * (axes law (m+1)).real {x | 0 < f x} * (axes law (m+1)).real {x | f x < 0} := by
  refine ⟨?_,mismatch_mass (continuous_sphere hf).measurable⟩
  by_cases hne : f = 0
  · simp [hne]
  have h := (sign_chain hf hne heq).mono fun _ hp => hp.2
  have hz : pairLaw (m+1) {p | f p.1 * f p.2 < 0} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro p hp
    exact not_lt_of_ge (le_of_lt (show f p.1 * f p.2 < 0 from hp))
  rw [measureReal_def,hz,ENNReal.toReal_zero]

theorem common_sign (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f) :
    (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0) := by
  obtain ⟨h₁,h₂⟩ := mismatch_zero hf heq
  have hz := (h₁.trans h₂).symm
  rw [mul_assoc] at hz
  have hc := continuous_sphere hf
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num)) with h|h
  · right
    intro x
    exact le_of_not_gt fun hx => (patch_positive (isOpen_lt continuous_const hc)
      ⟨x,hx⟩).ne' ((measureReal_eq_zero_iff).mp h)
  left
  intro x
  exact le_of_not_gt fun hx => (patch_positive (isOpen_lt hc continuous_const)
    ⟨x,hx⟩).ne' ((measureReal_eq_zero_iff).mp h)

theorem equality_case (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f) :
    ReviewMaskavg.full law f = normMean law f := by
  unfold ReviewMaskavg.full normMean
  rcases common_sign hf heq with h|h
  · rw [abs_of_nonneg (integral_nonneg h)]
    simp only [abs_of_nonneg (h _)]
  rw [abs_of_nonpos (integral_nonpos h),← integral_neg]
  simp only [abs_of_nonpos (h _)]

end
end Paper.RouteSphere
