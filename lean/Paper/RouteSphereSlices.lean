import Paper.RouteSphereZero

/-!
# S4. Equality on almost every slice of the normalized product sphere

Disintegrating off coordinate i gives an outer integral on the m shared
axes. Equality for the average over i forces every nonnegative slice gap
to vanish almost everywhere. Two independent draws on that slice then
have values with nonnegative product.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open Finset MeasureTheory FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ} {f : Cube (m+1) Sphere → ℝ}

theorem sliced_norm (hc : Continuous f) (i : Fin (m+1)) :
    Integrable (fun x => ∫ u, |f (insertAxis i x u)| ∂law) (axes law m) ∧
    (∫ x, ∫ u, |f (insertAxis i x u)| ∂law ∂axes law m) = normMean law f := by
  have hi : Integrable (fun z => |f z|) (axes law (m+1)) :=
    hc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := insertAxis_law i
  have hj := (h.integrable_comp hi.aestronglyMeasurable).mpr hi
  exact ⟨hj.integral_prod_left,(integral_prod _ hj).symm.trans (map_mean h hc.abs.measurable)⟩

theorem avg_slice (f : Cube (m+1) Sphere → ℝ) (i : Fin (m+1)) (x : Cube m Sphere)
    (t : Sphere) : avg f i (insertAxis i x t) = ∫ u, f (insertAxis i x u) ∂law := by
  simp only [avg,insertAxis,Fin.update_insertNth]

theorem slice_integrable (hf : SeparatelyAffine f) (i : Fin (m+1)) (x : Cube m Sphere) :
    Integrable (fun u => f (insertAxis i x u)) law := by
  have hc : Continuous (insertAxis i x) := by
    refine continuous_pi fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with rfl|⟨k,rfl⟩
    · simpa only [insertAxis,Fin.insertNth_apply_same] using
        (continuous_id : Continuous fun u : Sphere => u)
    simpa only [insertAxis,Fin.insertNth_apply_succAbove] using
      (continuous_const : Continuous fun _ : Sphere => x k)
  exact ((continuous_sphere hf).comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def gap (f : Cube (m+1) Sphere → ℝ) (i : Fin (m+1)) (x : Cube m Sphere) :=
  (∫ u, |f (insertAxis i x u)| ∂law) - |∫ u, f (insertAxis i x u) ∂law|

theorem gap_formula (hf : SeparatelyAffine f) (i : Fin (m+1)) :
    Integrable (gap f i) (axes law m) ∧
    (∫ x, gap f i x ∂axes law m) = normMean law f - normMean law (avg f i) := by
  obtain ⟨hi,he⟩ := sliced_norm (continuous_sphere hf) i
  obtain ⟨hi',he'⟩ := sliced_norm (continuous_avg hf i) i
  simp only [avg_slice,integral_const,measureReal_univ_eq_one,one_smul] at hi' he'
  refine ⟨hi.sub hi',?_⟩
  rw [← he,← he',← integral_sub hi hi']
  rfl

theorem gap_sum (hf : SeparatelyAffine f) :
    normMean law f - oneLoss f =
      (∑ i, ∫ x, gap f i x ∂axes law m) / ((m+1 : ℕ):ℝ) := by
  simp_rw [fun i => (gap_formula hf i).2]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (show ((m+1:ℕ):ℝ) ≠ 0 by positivity)]
  rfl

theorem zero_gap (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f)
    (i : Fin (m+1)) : ∀ᵐ x ∂axes law m, gap f i x = 0 := by
  have hn (j : Fin (m+1)) (x : Cube m Sphere) : 0 ≤ gap f j x :=
    sub_nonneg.mpr abs_integral_le_integral_abs
  have hh := gap_sum hf
  rw [heq,sub_self] at hh
  have hz := (div_eq_zero_iff.mp hh.symm).resolve_right (by positivity)
  have hs := (sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg
    (μ := axes law m) (hn j))).mp hz i (mem_univ _)
  exact (integral_eq_zero_iff_of_nonneg (hn i) (gap_formula hf i).1).mp hs

theorem slice_sign (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f)
    (i : Fin (m+1)) :
    ∀ᵐ x ∂axes law m, (∀ᵐ u ∂law, f (insertAxis i x u) ≤ 0) ∨
      (∀ᵐ u ∂law, 0 ≤ f (insertAxis i x u)) :=
  (zero_gap hf heq i).mono fun x hx =>
    ReviewMaskavg.slice_sign (slice_integrable hf i x) hx

/-- Condition on just the shared m axes. Each remaining pair is sampled
from the product of two independent copies of the normalized area law. -/
theorem slice_pair (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f)
    (i : Fin (m+1)) :
    ∀ᵐ p ∂(axes law m).prod (law.prod law),
      0 ≤ f (insertAxis i p.1 p.2.1) * f (insertAxis i p.1 p.2.2) := by
  have hm := (continuous_sphere hf).measurable.comp (insertAxis_law i).measurable
  have hm₁ := hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
    Measurable fun p : Cube m Sphere × Sphere × Sphere => (p.1,p.2.1))
  have hm₂ := hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
    Measurable fun p : Cube m Sphere × Sphere × Sphere => (p.1,p.2.2))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (hm₁.mul hm₂))).mpr
  filter_upwards [slice_sign hf heq i] with x hx
  rcases hx with h|h
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
    exact mul_nonneg_of_nonpos_of_nonpos hp hq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
  exact mul_nonneg hp hq

end
end Paper.RouteSphere
