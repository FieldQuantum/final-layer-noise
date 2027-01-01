import Paper.ReviewMaskavgSpace

/-!
# S4. A common strictly positive gap by compactness
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

open Paper.Circuit Paper.HaarMeasure Paper.SphereAxis
variable {m : ℕ} {g h : Frame m → ℝ}

/-- The maximum is attained and cannot equal one by the equality case. -/
theorem maximum_lt_one (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ b : ℝ, b < 1 ∧ (∃ f ∈ normalized m r, single concreteAxisLaw f.val = b) ∧
      ∀ f ∈ normalized m r, single concreteAxisLaw f.val ≤ b := by
  obtain ⟨f,hf,hmax⟩ := (normalized_compact m r).exists_isMaxOn (normalized_nonempty hm hr)
    (continuous_single hm).continuousOn
  refine ⟨single concreteAxisLaw f.val,?_,⟨f,hf,rfl⟩,fun _ h => hmax h⟩
  have h := functionals (belongs f) hm
  have he : single concreteAxisLaw f.val ≠ normMean haarU2 f.val := by
    intro heq
    have he' := equality_case (belongs f) heq
    exact (hf.2.trans_lt hr').ne (he'.trans hf.1)
  exact (lt_of_le_of_ne h.2 he).trans_eq hf.1

theorem common_gap {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k, 0 < k → k ≤ M →
      ∀ f ∈ normalized k r, single concreteAxisLaw f.val ≤ 1-η := by
  have he (k : ℕ) (hk : 0 < k) : ∃ t : ℝ, 0 < t ∧
      ∀ f ∈ normalized k r, single concreteAxisLaw f.val ≤ 1-t := by
    obtain ⟨b,hb,_,hb'⟩ := maximum_lt_one hk hr hr'
    exact ⟨1-b,sub_pos.mpr hb,fun f hf => (hb' f hf).trans_eq (by ring)⟩
  choose! t ht hle using he
  have hne : (Icc 1 M).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hM⟩⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image (Icc 1 M) t hne
  refine ⟨min (t i) (1/2),lt_min (ht i (mem_Icc.mp hi).1) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro k hk hkm f hf
  exact (hle k hk f hf).trans (sub_le_sub_left
    ((min_le_left _ _).trans (hl k (mem_Icc.mpr ⟨hk,hkm⟩))) _)

theorem compact_comparison {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k, 0 < k → k ≤ M →
      ∀ g : Frame k → ℝ, AffineAxes concreteAxisLaw g →
        (full haarU2 g ≤ r * normMean haarU2 g →
          single concreteAxisLaw g ≤ (1-η)*normMean haarU2 g) ∧
        (r * normMean haarU2 g < full haarU2 g →
          single concreteAxisLaw g < (1-η)*normMean haarU2 g + η/r*full haarU2 g) ∧
        single concreteAxisLaw g ≤ (1-η)*normMean haarU2 g + η/r*full haarU2 g := by
  obtain ⟨η,hη,hη',hgap⟩ := common_gap hM hr.le hr'
  refine ⟨η,hη,hη',?_⟩
  intro k hk hkm g hg
  have hs := (functionals hg hk).2
  have low (h : full haarU2 g ≤ r * normMean haarU2 g) :
      single concreteAxisLaw g ≤ (1-η)*normMean haarU2 g := by
    rcases (normMean_nonnegative haarU2 g).eq_or_lt with he|hp
    · rw [← he,mul_zero]
      exact hs.trans_eq he.symm
    let f := ofAffine (affine_div hg (normMean haarU2 g))
    have hf : f ∈ normalized k r := by
      refine ⟨(FinalLayer.norm_div haarU2 g hp).trans (div_self hp.ne'),?_⟩
      exact (full_div haarU2 g hp).trans_le ((div_le_iff₀ hp).mpr h)
    exact (div_le_iff₀ hp).mp ((single_div concreteAxisLaw g hp).symm.trans_le
      (hgap k hk hkm f hf))
  have high (h : r * normMean haarU2 g < full haarU2 g) :
      single concreteAxisLaw g < (1-η)*normMean haarU2 g + η/r*full haarU2 g := by
    have hh := mul_lt_mul_of_pos_left h (div_pos hη hr)
    rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'] at hh
    linarith only [hs,hh]
  refine ⟨low,high,?_⟩
  rcases le_or_gt (full haarU2 g) (r * normMean haarU2 g) with h|h
  · exact (low h).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hη.le hr.le) (abs_nonneg _)))
  exact (high h).le

end
end Paper.ReviewMaskavg
