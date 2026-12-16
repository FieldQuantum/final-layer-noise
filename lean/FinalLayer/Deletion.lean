import FinalLayer.Records

/-! Integrate the signed measurement table over the original circuit and
sum over exterior records. The rotation and Born identities are explicit. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α U Z : Type*} [MeasurableSpace α] [MeasurableSpace U] [Fintype Z]
variable {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]
variable {m : ℕ} {A : AxisLaw μ}

/-- A bounded, measurable statistic of the original circuit. -/
structure Statistic (f : U → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ B : ℝ, ∀ u, |f u| ≤ B

theorem stat_int {f : U → ℝ} (h : Statistic f) : Integrable f ν := by
  obtain ⟨B,hB⟩ := h.bound
  exact bounded_int h.meas hB

theorem stat_sum {f : Z → U → ℝ} (h : ∀ z, Statistic (f z)) :
    Statistic (fun u => ∑ z, f z u) := by
  choose B hb using fun z => (h z).bound
  exact ⟨Finset.measurable_sum _ (fun z _ => (h z).meas), ∑ z, B z, fun u =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => hb z u))⟩

theorem stat_table {T : U → Bits m → ℝ} (h : ∀ s, Statistic (fun u => T u s)) :
    Statistic (fun u => tableNorm (T u)) ∧
    (∀ i, Statistic (fun u => eraseOne (T u) i)) ∧
    Statistic (fun u => eraseAll (T u)) := by
  have ab : ∀ f : U → ℝ, Statistic f → Statistic (fun u => |f u|) := by
    intro f hf
    exact ⟨meas_abs hf.meas, by simpa using hf.bound⟩
  refine ⟨stat_sum (fun s => ab _ (h s)), ?_, ab _ (stat_sum h)⟩
  intro i
  refine stat_sum (fun s => ab _ ?_)
  obtain ⟨B,hB⟩ := (h s).bound
  obtain ⟨C,hC⟩ := (h (toggle i s)).bound
  refine ⟨((h s).meas.add (h (toggle i s)).meas).div_const _, (B+C)/2, ?_⟩
  intro u
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hB u) (hC u)))
    (by norm_num)

variable {R : Cube m α → U → U}

def rotated (μ : Measure α) (R : Cube m α → U → U) (f : U → ℝ) (u : U) :=
  ∫ x, f (R x u) ∂axes μ m

theorem rotate_mean (hR : Measurable (fun p : U × Cube m α => R p.2 p.1))
    (hi : ∀ x, MeasurePreserving (R x) ν ν) {f : U → ℝ} (hf : Statistic f) :
    Integrable (rotated μ R f) ν ∧
    (∫ u, rotated μ R f u ∂ν) = ∫ u, f u ∂ν := by
  obtain ⟨B,hB⟩ := hf.bound
  have hj : Integrable (fun p : U × Cube m α => f (R p.2 p.1)) (ν.prod (axes μ m)) :=
    bounded_int (hf.meas.comp hR) (B := B) (fun _ => hB _)
  refine ⟨hj.integral_prod_left, ?_⟩
  unfold rotated
  rw [← integral_prod _ hj, integral_prod_symm _ hj]
  simp_rw [fun x => map_mean (hi x) hf.meas]
  simp

omit [IsProbabilityMeasure ν] in
theorem mean_comparison {f : Fin m → U → ℝ} {g h : U → ℝ} {a b : ℝ}
    (hf : ∀ i, Integrable (f i) ν) (hg : Integrable g ν) (hh : Integrable h ν)
    (hfix : ∀ u, (∑ i, f i u)/(m:ℝ) ≤ a*g u + b*h u) :
    (∑ i, ∫ u, f i u ∂ν)/(m:ℝ) ≤ a*(∫ u, g u ∂ν) + b*(∫ u, h u ∂ν) := by
  have hs : ∀ i ∈ (univ : Finset (Fin m)), Integrable (f i) ν := fun i _ => hf i
  have hl : Integrable (fun u => (∑ i, f i u)/(m:ℝ)) ν :=
    (integrable_finset_sum _ hs).div_const _
  have hr : Integrable (fun u => a*g u + b*h u) ν :=
    (hg.const_mul a).add (hh.const_mul b)
  have he := integral_mono hl hr hfix
  rw [integral_div, integral_finset_sum _ hs, integral_add (hg.const_mul a) (hh.const_mul b),
    integral_const_mul,integral_const_mul] at he
  exact he

/-- S47. The exterior alphabet may include any records kept after
other blocks have been partially or completely deleted. -/
theorem deletion {T : U → Z → Bits m → ℝ} {G : U → Z → Cube m α → ℝ}
    (hR : Measurable (fun p : U × Cube m α => R p.2 p.1))
    (hi : ∀ x, MeasurePreserving (R x) ν ν)
    (ht : ∀ z s, Statistic (fun u => T u z s))
    (ha : ∀ u z, AffineAxes A (G u z))
    (born : ∀ x u z, T (R x u) z = score A (G u z) x)
    (hm : 0 < m) {r η : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hη : 0 ≤ η) (hu : η ≤ lossRate m r) :
    (∑ i, ∫ u, ∑ z, eraseOne (T u z) i ∂ν)/(m:ℝ) ≤
      (1-η)*(∫ u, ∑ z, tableNorm (T u z) ∂ν) +
      η/r * (∫ u, ∑ z, eraseAll (T u z) ∂ν) := by
  let f := fun i z u => eraseOne (T u z) i
  let g := fun z u => tableNorm (T u z)
  let h := fun z u => eraseAll (T u z)
  have hf : ∀ i z, Statistic (f i z) := fun i z => (stat_table (ht z)).2.1 i
  have hg : ∀ z, Statistic (g z) := fun z => (stat_table (ht z)).1
  have hh : ∀ z, Statistic (h z) := fun z => (stat_table (ht z)).2.2
  have hz : ∀ z, (∑ i, ∫ u, f i z u ∂ν)/(m:ℝ) ≤
      (1-η)*(∫ u, g z u ∂ν) + η/r*(∫ u, h z u ∂ν) := by
    intro z
    have hi' := fun i => rotate_mean (μ := μ) hR hi (hf i z)
    have hg' := rotate_mean (μ := μ) hR hi (hg z)
    have hh' := rotate_mean (μ := μ) hR hi (hh z)
    simp_rw [← hg'.2, ← hh'.2, fun i => (hi' i).2.symm]
    apply mean_comparison (fun i => (hi' i).1) hg'.1 hh'.1
    intro u
    simp only [f,g,h,rotated,born]
    exact block_record (ha u z) hm hr hr' hη hu
  have hx : ∀ i, (∫ u, ∑ z, eraseOne (T u z) i ∂ν) = ∑ z, ∫ u, f i z u ∂ν :=
    fun i => integral_finset_sum _ (fun z _ => stat_int (hf i z))
  simp_rw [hx]
  rw [sum_comm, sum_div, integral_finset_sum _ (fun z _ => stat_int (hg z)),
    integral_finset_sum _ (fun z _ => stat_int (hh z)), mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun z _ => hz z)

end
end FinalLayer
