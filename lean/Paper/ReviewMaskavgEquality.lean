import Paper.ReviewMaskavgGap

/-!
# S4. Null zeros and propagation of signs through coordinate resampling
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {m : ℕ} {A : AxisLaw μ} {g h : Cube m α → ℝ}
variable [IsProbabilityMeasure μ]

/-- The quantitative small ball estimate also controls the exact zero set.
No regularity of the conditional coefficients needs to be assumed. -/
theorem nonzero_ae (hg : AffineAxes A g) (hne : g ≠ 0) :
    ∀ᵐ x ∂axes μ m, g x ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  change g x ≠ 0 at hx
  let f := fun y => if g y = 0 then (1:ℝ) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_eq_fun hg.meas measurable_const)
    measurable_const measurable_const
  have hi := bounded_int (μ := axes μ m) hf (B := 1) (by
    intro y; unfold f; split <;> norm_num)
  have hp (y) : 0 ≤ f y := by unfold f; split <;> norm_num
  let I := ∫ y, f y ∂axes μ m
  suffices hz : I = 0 by
    have ha := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
    filter_upwards [ha] with y hy
    intro h
    simp [f,h] at hy
  apply le_antisymm _ (integral_nonneg hp)
  by_contra! hI
  let δ := min (1/2) (I/(8*((m:ℝ)+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < 8*((m:ℝ)+1))).mp
    (show δ ≤ I/(8*((m:ℝ)+1)) from min_le_right _ _)
  have hnorm : 1 ≤ |g x/g x| := by rw [div_self hx,abs_one]
  have hb := product_small_ball (affine_div hg (g x)) hnorm hd.le (min_le_left _ _)
  have hl : I ≤ 4*(m:ℝ)*δ := by
    apply le_trans _ hb
    apply integral_mono hi (int_small measurable_const (hg.meas.div_const _))
    intro y
    by_cases hy : g y = 0
    · simp [f,small,hy,pow_pos hd m]
    · simp only [f,if_neg hy,small]
      split <;> norm_num
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) m)]

theorem equality_flag (hg : AffineAxes A g) (hne : g ≠ 0)
    (heq : single A g = normMean μ g) (i : Fin m) :
    ∀ᵐ x ∂axes μ m, positiveFlag (g x) = positiveFlag (midpoint A g i x) := by
  have h := mean_deficit hg i
  rw [equality_coordinate hg heq i,sub_self] at h
  have hn (x : Cube m α) : 0 ≤ deficit (g x) (midpoint A g i x) := by
    unfold deficit positiveFlag
    split <;> linarith [le_abs_self (g x),neg_le_abs (g x)]
  have ht := (integral_eq_zero_iff_of_nonneg hn (deficit_int hg i)).mp h
  filter_upwards [ht,nonzero_ae hg hne] with x hx hx'
  change deficit (g x) (midpoint A g i x) = 0 at hx
  unfold deficit positiveFlag at hx
  unfold positiveFlag
  rcases lt_or_gt_of_ne hx' with hp|hp
  · rw [abs_of_neg hp] at hx
    rw [if_neg (not_le.mpr hp)]
    split <;> split at hx <;> first | contradiction | linarith
  · rw [abs_of_pos hp] at hx
    rw [if_pos hp.le]
    split <;> split at hx <;> first | contradiction | linarith

theorem splice_nonzero (hg : AffineAxes A g) (hne : g ≠ 0) :
    ∀ᵐ p ∂(axes μ m).prod (axes μ m), ∀ j : ℕ, g (splice j p.1 p.2) ≠ 0 :=
  ae_all_iff.mpr fun j => (splice_law μ j).quasiMeasurePreserving.ae (nonzero_ae hg hne)

theorem splice_equality (hg : AffineAxes A g) (hne : g ≠ 0)
    (heq : single A g = normMean μ g) :
    ∀ᵐ p ∂(axes μ m).prod (axes μ m), positiveFlag (g p.1) = positiveFlag (g p.2) := by
  have step (i : Fin m) : ∀ᵐ p ∂(axes μ m).prod (axes μ m),
      positiveFlag (g (splice i.val p.1 p.2)) =
        positiveFlag (g (splice (i.val+1) p.1 p.2)) := by
    have h := equality_flag hg hne heq i
    filter_upwards [(splice_law μ i.val).quasiMeasurePreserving.ae h,
      (splice_law μ (i.val+1)).quasiMeasurePreserving.ae h] with p hp hq
    refine hp.trans (Eq.trans ?_ hq.symm)
    have hs := (splice_update i p.1 p.2 (p.2 i)).2
    rw [Function.update_eq_self] at hs
    exact congrArg positiveFlag ((midpoint_update hg i (splice i.val p.1 p.2) (p.2 i)).symm.trans
      (congrArg (midpoint A g i) hs.symm))
  filter_upwards [ae_all_iff.mpr step] with p hp
  have ha (n : ℕ) (hn : n ≤ m) :
      positiveFlag (g p.1) = positiveFlag (g (splice n p.1 p.2)) := by
    induction n with
    | zero => rw [splice_zero]
    | succ n ih => exact (ih (by omega)).trans (hp ⟨n,hn⟩)
  simpa only [splice_end] using ha m le_rfl

theorem equality_probability (hg : AffineAxes A g) (hne : g ≠ 0)
    (heq : single A g = normMean μ g) :
    let P := axes μ m
    (P.prod P).real {p | g p.1 * g p.2 < 0} = 0 ∧
    2*P.real {x | 0 < g x} * P.real {x | g x < 0} = 0 := by
  intro P
  have he := splice_equality hg hne heq
  have hu : P.prod P {p | g p.1 * g p.2 < 0} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp he)
    intro p hp h
    change g p.1 * g p.2 < 0 at hp
    rcases mul_neg_iff.mp hp with ⟨hp,hq⟩|⟨hp,hq⟩
    · simp [positiveFlag,hp.le,not_le.mpr hq] at h
    · simp [positiveFlag,hq.le,not_le.mpr hp] at h
  refine ⟨(measureReal_eq_zero_iff).mpr hu,?_⟩
  let S := {x | 0 < g x}
  let T := {x | g x < 0}
  have hm : P.prod P (S ×ˢ T) = 0 := by
    refine measure_mono_null ?_ hu
    intro p hp
    exact mul_neg_of_pos_of_neg (show 0 < g p.1 from hp.1) (show g p.2 < 0 from hp.2)
  rw [Measure.prod_prod] at hm
  change 2*P.real S*P.real T = _
  rw [mul_assoc,measureReal_def,measureReal_def,← ENNReal.toReal_mul,hm]
  simp

theorem equality_sign (hg : AffineAxes A g) (heq : single A g = normMean μ g) :
    (∀ᵐ x ∂axes μ m, 0 ≤ g x) ∨ (∀ᵐ x ∂axes μ m, g x ≤ 0) := by
  by_cases hne : g = 0
  · simp [hne]
  have h := (equality_probability hg hne heq).2
  rw [mul_assoc] at h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)) with h|h
  · right
    rw [ae_iff]
    simpa using (measureReal_eq_zero_iff).mp h
  · left
    rw [ae_iff]
    simpa using (measureReal_eq_zero_iff).mp h

theorem equality_case (hg : AffineAxes A g) (heq : single A g = normMean μ g) :
    full μ g = normMean μ g := by
  unfold full normMean
  rcases equality_sign hg heq with h|h
  · rw [abs_of_nonneg (integral_nonneg_of_ae h)]
    exact integral_congr_ae (h.mono fun _ hx => (abs_of_nonneg hx).symm)
  · rw [abs_of_nonpos (integral_nonpos_of_ae h),← integral_neg]
    exact integral_congr_ae (h.mono fun _ hx => (abs_of_nonpos hx).symm)

end
end Paper.ReviewMaskavg
