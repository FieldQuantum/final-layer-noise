import FinalLayer.Coupling

/-! Homogeneous coordinate estimate and uniform choice over block sizes. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
variable {A : AxisLaw μ} {g : Cube m α → ℝ}

theorem norm_div (μ : Measure α) (g : Cube m α → ℝ) {a : ℝ} (ha : 0 < a) :
    normMean μ (fun x => g x / a) = normMean μ g / a := by
  unfold normMean
  simp_rw [abs_div, abs_of_pos ha]
  rw [integral_div]

theorem midpoint_div (A : AxisLaw μ) (g : Cube m α → ℝ) (a : ℝ) (i : Fin m) :
    midpoint A (fun x => g x / a) i = fun x => midpoint A g i x / a := by
  funext x
  unfold midpoint
  ring

/-- S41 for an actual independent product using one-dimensional cap bounds. -/
theorem affine_average [IsProbabilityMeasure μ] (H : AffineAxes A g) (hm : 0 < m)
    {r η : ℝ} (hr : 0 < r) (hr' : r < 1) (hη : 0 ≤ η) (hu : η ≤ lossRate m r) :
    (∑ i, normMean μ (midpoint A g i))/(m:ℝ) ≤
      (1-η)*normMean μ g + η/r * |∫ x, g x ∂axes μ m| := by
  have hn : 0 ≤ normMean μ g := integral_nonneg fun _ => abs_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · have hs := sum_le_sum (s := univ) (fun i _ => midpoint_contracts H i)
    rw [← hz] at hs ⊢
    simp only [sum_const_zero] at hs
    rw [mul_zero, zero_add]
    exact (div_nonpos_of_nonpos_of_nonneg hs (by positivity)).trans (by positivity)
  let a := normMean μ g
  have ha : 0 < a := hp
  have hnorm : normMean μ (fun x => g x/a) = 1 := by
    rw [norm_div μ g ha]
    exact div_self ha.ne'
  have h := normalized_axes (affine_div H a) hnorm hm hr hr' hη hu
  rw [Finset.sum_range, integral_div, abs_div, abs_of_pos ha] at h
  simp only [asNat, Fin.isLt, dif_pos, Fin.eta, midpoint_div, norm_div _ _ ha] at h
  rw [← sum_div, div_right_comm, ← mul_div_assoc, div_le_iff₀ ha] at h
  rw [add_mul,div_mul_cancel₀ _ ha.ne'] at h
  exact h

/-- A strictly positive common rate for all nonempty blocks up to size M. -/
theorem uniform_loss_rate {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ k : ℕ, 0 < k → k ≤ M → η₀ ≤ lossRate k r := by
  have hne : (Icc 1 M).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hM⟩⟩
  obtain ⟨u,hu,he⟩ := exists_min_image (Icc 1 M) (fun k => lossRate k r) hne
  exact ⟨lossRate u r, (cutoff_bounds (mem_Icc.mp hu).1 hr hr').2.2,
    fun k hk hkm => he k (mem_Icc.mpr ⟨hk,hkm⟩)⟩

end
end FinalLayer
