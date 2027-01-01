import Paper.ShellJointStopShape
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Continuous stopping integral and discrete increments across all ten rows
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

open MeasureTheory Real Paper.ShellJoint.Stopping

variable {x z y a q ℓ : ℝ}

/-- Differential in SM S11 after expressing population in terms of t. -/
theorem population_density (hℓ : 3 < ℓ) (hy : 0 < y) :
    deriv (population ℓ) y / y = 1/y + 1/(2*(ℓ-3)^2) := by
  have h := (hasDerivAt_id' y).add (((hasDerivAt_id' y).pow 2).div_const (4*(ℓ-3)^2))
  have hn : 0 < ℓ-3 := by linarith
  rw [show population ℓ = fun t => t + t^2/(4*(ℓ-3)^2) by rfl,h.deriv]
  norm_num
  field_simp
  ring

private theorem primitive_integral (q : ℝ) (hz : 0 < z) (hzy : z ≤ y) :
    IntervalIntegrable (fun u => 1/u + q) volume z y ∧
      (∫ u in z..y, 1/u + q) = base q y - base q z := by
  have hy := hz.trans_le hzy
  have h : IntervalIntegrable (fun u : ℝ => 1/u) volume z y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hzy
    exact continuousOn_const.div continuousOn_id (fun u hu => (hz.trans_le hu.1).ne')
  have hc : IntervalIntegrable (fun _ => q) volume z y := intervalIntegrable_const
  refine ⟨h.add hc,?_⟩
  rw [intervalIntegral.integral_add h hc,integral_one_div_of_pos hz hy,
    intervalIntegral.integral_const,smul_eq_mul,log_div hy.ne' hz.ne']
  unfold base
  ring

/-- Exact contribution on one interval before doubling. -/
theorem row_integral (p ℓ : ℝ) (hz : 0 < z) (hzy : z ≤ y) :
    (∫ u in z..y, (1/u + 1/(2*(ℓ-3)^2))/p) =
      (log (y/z) + (y-z)/(2*(ℓ-3)^2))/p := by
  rw [intervalIntegral.integral_div,(primitive_integral _ hz hzy).2,
    log_div (hz.trans_le hzy).ne' hz.ne']
  unfold base
  ring

private theorem clipped_integral (f : ℝ → ℝ) (a : ℝ) (hzy : z ≤ y) :
    (∫ u in z..y, (Set.Iio a).indicator f u) =
      ∫ u in min z a..min y a, f u := by
  have he : Set.Ioo z y ∩ Set.Iio a = Set.Ioo (min z a) (min y a) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ioo,Set.mem_Iio,min_lt_iff,lt_min_iff]
    exact ⟨fun h => ⟨Or.inl h.1.1,h.1.2,h.2⟩,fun h =>
      ⟨⟨h.1.resolve_right (not_lt_of_ge h.2.2.le),h.2.1⟩,h.2.2⟩⟩
  rw [intervalIntegral.integral_of_le hzy,integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Iio,he,
    intervalIntegral.integral_of_le (min_le_min_right a hzy),integral_Ioc_eq_integral_Ioo]


private def Integrates (T : Profile) : Prop :=
  ∀ (q : ℝ) {z y : ℝ}, 0 < z → z ≤ y →
    IntervalIntegrable (fun u => T.price u * (1/u + q)) volume z y ∧
      (∫ u in z..y, T.price u * (1/u + q)) = T.primitive q y - T.primitive q z

private theorem last_integrates (p : ℝ) : Integrates (Profile.last p) := by
  intro q z y hz hzy
  obtain ⟨hi,he⟩ := primitive_integral q hz hzy
  refine ⟨hi.const_mul p,?_⟩
  simp only [Profile.last,intervalIntegral.integral_const_mul,he,mul_sub]

private theorem prepend_integrates {T : Profile} (h : Integrates T)
    {p a : ℝ} {ha : 0 < a} {ht : a ≤ T.endpoint} {hp : T.first ≤ p} :
    Integrates (T.prepend a p ha ht hp) := by
  intro q z y hz hzy
  obtain ⟨hi,he⟩ := h q hz hzy
  let f := fun u : ℝ => (p-T.first)*(1/u + q)
  have hc : IntervalIntegrable ((Set.Iio a).indicator f) volume z y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hzy]
    apply IntegrableOn.indicator _ measurableSet_Iio
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hzy]
    exact (primitive_integral q hz hzy).1.const_mul _
  have ht' : (fun u => (T.prepend a p ha ht hp).price u * (1/u + q)) =
      fun u => (Set.Iio a).indicator f u + T.price u * (1/u + q) := by
    funext u
    simp only [Profile.prepend,Set.indicator,Set.mem_Iio,f]
    split
    · next hu =>
      rw [T.initial u (hu.trans_le ht)]
      ring
    · rw [zero_add]
  rw [ht']
  refine ⟨hc.add hi,?_⟩
  rw [intervalIntegral.integral_add hc hi,he,clipped_integral f a hzy]
  unfold f
  rw [intervalIntegral.integral_const_mul,
    (primitive_integral q (lt_min hz ha) (min_le_min_right a hzy)).2]
  simp only [Profile.prepend]
  ring

private theorem integrates10 : Integrates band10 := last_integrates (100/420)
private theorem integrates9 : Integrates band9 := by
  unfold band9
  exact prepend_integrates integrates10
private theorem integrates8 : Integrates band8 := by
  unfold band8
  exact prepend_integrates integrates9
private theorem integrates7 : Integrates band7 := by
  unfold band7
  exact prepend_integrates integrates8
private theorem integrates6 : Integrates band6 := by
  unfold band6
  exact prepend_integrates integrates7
private theorem integrates5 : Integrates band5 := by
  unfold band5
  exact prepend_integrates integrates6
private theorem integrates4 : Integrates band4 := by
  unfold band4
  exact prepend_integrates integrates5
private theorem integrates3 : Integrates band3 := by
  unfold band3
  exact prepend_integrates integrates4
private theorem integrates2 : Integrates band2 := by
  unfold band2
  exact prepend_integrates integrates3
private theorem integrates1 : Integrates band1 := by
  unfold band1
  exact prepend_integrates integrates2

/-- The finite increment used in the stopping proof is precisely the integral
of the printed density, including its jumps at scaled row endpoints. -/
theorem stopping_integral (q : ℝ) (hz : 0 < z) (hzy : z ≤ y) :
    (∫ u in z..y, weight u * (1/u + q)) = potential q y - potential q z :=
  (integrates1 q hz hzy).2


/-- The population term at a failed test is covered even if the endpoints
of the step lie several bands apart. The variable u is t divided by x². -/
theorem integral_covers_step (hx : 0 < x) (hℓ : 3 < ℓ) (hz : 0 < z) (hzy : z ≤ y) :
    weight (y/x^2) * ((population ℓ y - population ℓ z)/y) ≤
      ∫ u in (z/x^2)..(y/x^2), weight u * (1/u + slope x ℓ) := by
  have h₁ : 0 < z/x^2 := by positivity
  have h₂ := div_le_div_of_nonneg_right hzy (sq_nonneg x)
  rw [stopping_integral _ h₁ h₂]
  exact (mul_le_mul_of_nonneg_left (base_step hx hℓ hz hzy) (weight_nonneg _)).trans
    (potential_step (by unfold Paper.ShellJoint.Stopping.slope; positivity) h₁ h₂)

theorem integral_budget (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ) :
    (∫ u in (10000/x^2)..(487872000), weight u * (1/u + slope x ℓ)) / √x <
      (48252/1000 + 4*log x/(32/100))/√x ∧
    (48252/1000 + 4*log x/(32/100))/√x ≤ 48252/1000 := by
  have hx' : 0 < x := by linarith
  have hu : 10000/x^2 ≤ 487872000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ hx (n := 2)]
  rw [stopping_integral _ (by positivity) hu,div_lt_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  exact ⟨endpoint_scaled hx hℓ,scaled_log hx⟩

end

end Paper.DepthGeometry
