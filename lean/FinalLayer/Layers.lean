import FinalLayer.Product

/-! Recover a first absolute moment from the concentration function by
a finite layer-cake sum. This avoids a continuity or density hypothesis. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def layer (h : ℝ) (j : ℕ) (x : ℝ) :=
  h - h * small (((j:ℝ)+1)*h) x

theorem layer_sum {h : ℝ} (hh : 0 ≤ h) (x : ℝ) (n : ℕ) :
    (∑ j ∈ range n, layer h j x) ≤ |x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases ht : |x| < ((n:ℝ)+1)*h
    · rw [sum_range_succ, show layer h n x = 0 by simp [layer,small,ht], add_zero]
      exact ih
    · have he : ∀ j ∈ range (n+1), layer h j x ≤ h := by
        intro j _
        unfold layer small
        split <;> linarith
      apply (sum_le_sum he).trans
      rw [sum_const, card_range, nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact le_of_not_gt ht

theorem layers_lower (h : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (h - (((j:ℝ)+1)*h^2))) =
      n*h - ((n:ℝ)*(n+1)/2)*h^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_add,Nat.cast_one]
    ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem cap_moment {f : α → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ t : ℝ, 0 ≤ t → R * (∫ v, small t (f v) ∂μ) ≤ t) :
    R ≤ 2 * ∫ v, |f v| ∂μ := by
  let I := ∫ v, |f v| ∂μ
  have hn : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  rcases hR.eq_or_lt with hz | hp
  · rw [← hz]; exact mul_nonneg (by norm_num) hn
  by_contra! h
  change 2 * I < R at h
  obtain ⟨n,hn'⟩ := exists_nat_gt (R/(R-2*I))
  have hd := sub_pos.mpr h
  have hN : 0 < (n:ℝ) := (div_pos hp hd).trans hn'
  have hbig := (div_lt_iff₀ hd).mp hn'
  let w := R/(n:ℝ)
  have hw : 0 < w := div_pos hp hN
  have hs := fun j : ℕ => int_small (μ := μ) (f := fun _ => ((j:ℝ)+1)*w) measurable_const hf
  have hl : ∀ j ∈ range n, Integrable (fun v => layer w j (f v)) μ :=
    fun j _ => (integrable_const w).sub ((hs j).const_mul w)
  have he := integral_mono (integrable_finset_sum _ hl) hi.abs (fun v => layer_sum hw.le (f v) n)
  rw [integral_finset_sum _ hl] at he
  have hj : ∀ j ∈ range n, w/R - ((j:ℝ)+1)*(w/R)^2 ≤
      (∫ v, layer w j (f v) ∂μ)/R := by
    intro j _
    have hb := hc (((j:ℝ)+1)*w) (by positivity)
    unfold layer
    rw [integral_sub (integrable_const _) ((hs j).const_mul w), integral_const_mul]
    rw [integral_const, show μ.real Set.univ = 1 by simp, one_smul]
    rw [show w/R - ((j:ℝ)+1)*(w/R)^2 = (w-w*(((j:ℝ)+1)*w/R))/R by ring]
    apply div_le_div_of_nonneg_right _ hp.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
      (by rw [mul_comm]; exact hb)) hw.le) _
  have hsum := sum_le_sum hj
  rw [layers_lower, ← sum_div] at hsum
  have hh := hsum.trans (div_le_div_of_nonneg_right he hp.le)
  change _ ≤ I/R at hh
  rw [show w/R = 1/(n:ℝ) by unfold w; field_simp; ring] at hh
  field_simp at hh
  have hh' := (div_le_div_iff₀ (by positivity) hp).mp hh
  linarith only [hh', mul_lt_mul_of_pos_left hbig hN]

end
end FinalLayer
