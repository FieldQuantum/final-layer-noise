import FinalLayer.Finite

/-!
# SM S11. Cancellation when a mask is hidden

The two laws share the same mixing weights. Their average conditional TV
minus the TV of the mixtures is exactly the opposite-sign mass cancelled
at the same observed output. The sign test includes zero-weight masks.
-/

set_option autoImplicit false
namespace Paper.NewFinite
open Finset FinalLayer
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X]

/-- Positive and negative discrepancy on one output cell, before taking
the absolute value after summing over the hidden index. -/
def cancelled (a : I → ℝ) : ℝ :=
  min (∑ i, max (a i) 0) (∑ i, max (-a i) 0)

theorem cancelled_nonneg (a : I → ℝ) : 0 ≤ cancelled a :=
  le_min (sum_nonneg fun _ _ => le_max_right _ _)
    (sum_nonneg fun _ _ => le_max_right _ _)

private theorem pos_sum (f : I → ℝ) (h : ∀ i, 0 ≤ f i) :
    (0 < ∑ i, f i) ↔ ∃ i, 0 < f i := by
  constructor
  · intro hs
    by_contra! hn
    exact (not_le.mpr hs) (sum_nonpos fun i _ => hn i)
  · rintro ⟨i,hi⟩
    exact sum_pos' (fun j _ => h j) ⟨i,mem_univ i,hi⟩

theorem cancelled_pos (a : I → ℝ) :
    0 < cancelled a ↔ (∃ i, 0 < a i) ∧ (∃ j, a j < 0) := by
  rw [cancelled,lt_min_iff,pos_sum _ (fun _ => le_max_right _ _),
    pos_sum _ (fun _ => le_max_right _ _)]
  simp [lt_max_iff]

private theorem cell_mass (a : I → ℝ) :
    (∑ i, |a i|) = |∑ i, a i| + 2 * cancelled a := by
  have h₁ : (∑ i, |a i|) = (∑ i, max (a i) 0) + ∑ i, max (-a i) 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (a i) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  have h₂ : (∑ i, a i) = (∑ i, max (a i) 0) - ∑ i, max (-a i) 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (a i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [h₁,h₂,cancelled]
  rcases le_total (∑ i, max (a i) 0) (∑ i, max (-a i) 0) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

def overlap (μ : I → ℝ) (P Q : I → X → ℝ) : ℝ :=
  ∑ x, cancelled (fun i => μ i * (P i x - Q i x))

theorem hidden_index {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) (P Q : I → X → ℝ) :
    (∑ i, μ i * tv (P i) (Q i)) = tv (push μ P) (push μ Q) + overlap μ P Q := by
  calc
    _ = (∑ x, ∑ i, |μ i * (P i x - Q i x)|) / 2 := by
      unfold tv
      simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
      simp only [mul_sum,abs_mul,abs_of_nonneg (hμ _)]
      rw [sum_comm]
    _ = (∑ x, (|push μ P x - push μ Q x| +
        2 * cancelled (fun i => μ i * (P i x - Q i x)))) / 2 := by
      refine congrArg (fun z : ℝ => z / 2) (sum_congr rfl fun x _ => ?_)
      simpa only [push,mul_sub,sum_sub_distrib] using cell_mass (fun i => μ i * (P i x - Q i x))
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,tv,overlap]
      ring

theorem overlap_pos (μ : I → ℝ) (P Q : I → X → ℝ) :
    0 < overlap μ P Q ↔ ∃ x,
      (∃ i, 0 < μ i * (P i x - Q i x)) ∧ (∃ j, μ j * (P j x - Q j x) < 0) := by
  rw [overlap,pos_sum _ (fun _ => cancelled_nonneg _)]
  simp only [cancelled_pos]

end
end Paper.NewFinite
