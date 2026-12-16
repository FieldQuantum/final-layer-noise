import FinalLayer.Flip

/-! S41 on the product law. Every coupling used by the resampling lemma
is constructed here, including the identification of both edge losses. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {m : ℕ} {A : AxisLaw μ} {g : Cube m α → ℝ}

theorem large_point {f : α → ℝ} (hi : Integrable f μ) (h : (∫ x, |f x| ∂μ) = 1) :
    ∃ x, 1 ≤ |f x| := by
  by_contra! hneg
  have ha : Integrable (fun x => 1-|f x|) μ := (integrable_const _).sub hi.abs
  have he : (∫ x, 1-|f x| ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) hi.abs, h]
    simp
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => (sub_pos.mpr (hneg x)).le) ha).mp he
  obtain ⟨x,hx⟩ := hz.exists
  exact (sub_pos.mpr (hneg x)).ne' hx

theorem independent_flags (f : α → ℝ) (hf : Measurable f) :
    let q := ∫ x, positiveFlag (f x) ∂μ
    (∫ z : α × α, |positiveFlag (f z.2) - positiveFlag (f z.1)| ∂μ.prod μ) = 2*q*(1-q) := by
  let u := fun x => positiveFlag (f x)
  have hi : Measurable u := meas_flag hf
  have hb : ∀ x, |u x| ≤ 1 := by
    intro x; unfold u positiveFlag; split <;> norm_num
  have h₁ : Integrable (fun z : α × α => u z.1) (μ.prod μ) :=
    bounded_int (hi.comp measurable_fst) (fun z => hb z.1)
  have h₂ : Integrable (fun z : α × α => u z.2) (μ.prod μ) :=
    bounded_int (hi.comp measurable_snd) (fun z => hb z.2)
  have h₃ : Integrable (fun z : α × α => u z.1 * u z.2) (μ.prod μ) := by
    apply bounded_int ((hi.comp measurable_fst).mul (hi.comp measurable_snd)) (B := 1)
    intro z
    simp only [Function.comp_apply, abs_mul]
    exact mul_le_one₀ (hb _) (abs_nonneg _) (hb _)
  have hid : ∀ z : α × α, |positiveFlag (f z.2) - positiveFlag (f z.1)| =
      u z.1 + u z.2 - 2 * (u z.1 * u z.2) := by
    intro z
    unfold u positiveFlag
    split_ifs <;> norm_num
  have ht : Integrable (fun z : α × α => u z.1 + u z.2) (μ.prod μ) := h₁.add h₂
  intro q
  simp_rw [hid]
  rw [integral_sub ht (h₃.const_mul _),integral_add h₁ h₂,
    integral_const_mul, integral_prod_mul, integral_fun_fst, integral_fun_snd]
  change _ = 2 * (∫ x, u x ∂μ) * (1 - ∫ x, u x ∂μ)
  rw [show μ.real Set.univ = 1 by simp, one_smul]
  ring

theorem slice_input_of_law {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (H : AffineAxes A g) (i : Fin m) (hn : normMean μ g = 1)
    (f : Ω → Cube m α) (hf : MeasurePreserving f ν (axes μ m))
    {t b : ℝ} (hsmall : (∫ x, small t (g x) ∂axes μ m) ≤ b) :
    SliceInput ν t b (normMean μ (midpoint A g i)) (fun z => g (f z))
      (fun z => midpoint A g i (f z)) := by
  have h := int_small (μ := axes μ m) (measurable_const (a := t)) H.meas
  refine ⟨(hf.integrable_comp (deficit_int H i).aestronglyMeasurable).mpr (deficit_int H i),
    ?_, (hf.integrable_comp h.aestronglyMeasurable).mpr h, ?_⟩
  · exact (map_mean hf (deficit_meas H i)).trans (by rw [mean_deficit H, hn])
  · exact (map_mean hf (meas_small (measurable_const (a := t)) H.meas)).le.trans hsmall

def asNat (f : Fin m → ℝ) (k : ℕ) := if h : k < m then f ⟨k,h⟩ else 0

def changeSignProb (m : ℕ) (r : ℝ) := (1-r)/(2*3^m)
def cutoff (m : ℕ) (r : ℝ) := changeSignProb m r / (16*(m:ℝ)^2)
def lossRate (m : ℕ) (r : ℝ) := (cutoff m r)^m * changeSignProb m r / (2*m)

theorem cutoff_bounds {r : ℝ} (hm : 0 < m) (hr : 0 < r) (hr' : r < 1) :
    0 < cutoff m r ∧ cutoff m r ≤ 1/2 ∧ 0 < lossRate m r := by
  have hp : 0 < changeSignProb m r := div_pos (sub_pos.mpr hr') (by positivity)
  have ha : 1 ≤ (3:ℝ)^m := one_le_pow₀ (by norm_num)
  have hb : changeSignProb m r ≤ 1 := by
    unfold changeSignProb
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hc : 0 < cutoff m r := by unfold cutoff; positivity
  refine ⟨hc, ?_, by unfold lossRate; positivity⟩
  unfold cutoff
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem normalized_axes (H : AffineAxes A g) (hn : normMean μ g = 1)
    (hm : 0 < m) {r η : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hη : 0 ≤ η) (hu : η ≤ lossRate m r) :
    (∑ j ∈ range m, asNat (fun i => normMean μ (midpoint A g i)) j)/(m:ℝ) ≤
      1-η + η/r * |∫ x, g x ∂axes μ m| := by
  let P := axes μ m
  let X := fun k (p : Cube m α × Cube m α) => splice k p.1 p.2
  let f := fun k p => g (X k p)
  let z := fun k p => asNat (fun i => midpoint A g i (X k p)) k
  let L := asNat fun i => normMean μ (midpoint A g i)
  have hX : ∀ k, MeasurePreserving (X k) (P.prod P) P := fun k => splice_law μ _
  have hf : ∀ k, Measurable (f k) := fun k => H.meas.comp (hX k).measurable
  have hmean : (∫ p, f 0 p ∂P.prod P) = ∫ x, g x ∂P := map_mean (hX 0) H.meas
  have habs : (∫ p, |f 0 p| ∂P.prod P) = 1 :=
    (map_mean (hX 0) (meas_abs H.meas)).trans hn
  have hflag : ∀ k, Integrable (fun p => positiveFlag (f k p)) (P.prod P) := by
    intro k
    apply bounded_int (meas_flag (hf k)) (B := 1)
    intro p
    unfold positiveFlag
    split <;> norm_num
  have hind : let q := ∫ p, positiveFlag (f 0 p) ∂P.prod P
              (∫ p, |positiveFlag (f m p) - positiveFlag (f 0 p)| ∂P.prod P) = 2*q*(1-q) := by
    intro q
    have he : q = ∫ x, positiveFlag (g x) ∂P := map_mean (hX 0) (meas_flag H.meas)
    rw [he]
    simpa only [f,X,splice_zero,splice_end] using independent_flags (μ := P) g H.meas
  have hb : ∀ p, |f 0 p| ≤ 3^m := by
    intro p
    have hs := product_sup H (X 0 p)
    change _ ≤ 3^m * normMean μ g at hs
    rwa [hn,mul_one] at hs
  have hi := affine_integrable H
  have hc : ∀ j < m, L j ≤ 1 := by
    intro j hj
    simp only [L, asNat, dif_pos hj]
    exact (midpoint_contracts H _).trans hn.le
  obtain ⟨hd,hd',_⟩ := cutoff_bounds hm hr hr'
  obtain ⟨x,hx⟩ := large_point hi hn
  have hs := product_small_ball H hx hd.le hd'
  have hgap := coordinate_average (ν := P.prod P) hm (by positivity : 0 < (3:ℝ)^m)
    hr hr' hη f z L ((hX 0).integrable_comp hi.aestronglyMeasurable |>.mpr hi)
    (hflag 0) hb habs ((hflag m).sub (hflag 0)).abs hind hc hu
  rw [← hmean]
  apply hgap
  · intro j hj
    simp only [L,z,asNat,dif_pos hj]
    exact slice_input_of_law H ⟨j,hj⟩ hn _ (hX j) hs
  · intro j hj
    let i : Fin m := ⟨j,hj⟩
    have he : (fun p => midpoint A g i (X j p)) = fun p => midpoint A g i (X (j+1) p) := by
      funext p
      have hh := (splice_update i p.1 p.2 (p.2 i)).2
      rw [Function.update_eq_self] at hh
      exact (midpoint_update H i (X j p) (p.2 i)).symm.trans
        (congrArg (midpoint A g i) hh.symm)
    simp only [L,z,asNat,dif_pos hj]
    rw [he]
    exact slice_input_of_law H i hn _ (hX (j+1)) hs

end
end FinalLayer
