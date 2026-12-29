import Unconditional.UnitaryHaar
import FinalLayer.Rotations
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Concrete `AxisLaw` on `S²` realized via normalized 4D Gaussian vectors in `ℂ²`
(paired with a fair sign bit for the measure-zero origin), together with an explicit
measurable `SU(2)` parameterization `blochUnit` satisfying `W† Z W = d · σ` and
`UniformProjection`. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory Matrix
noncomputable section

abbrev Gauss4Space := (ℝ × ℝ) × (ℝ × ℝ)
abbrev AxisSpace := Gauss4Space × Bool

def normSq2 (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

def normSq4 (v : Gauss4Space) : ℝ := normSq2 v.1 + normSq2 v.2

def gauss2Density (p : ℝ × ℝ) : ℝ := (2 * π)⁻¹ * exp (-normSq2 p / 2)

def gauss2 : Measure (ℝ × ℝ) :=
  volume.withDensity fun p => ENNReal.ofReal (gauss2Density p)

def gauss4 : Measure Gauss4Space := gauss2.prod gauss2

def fairBool : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac false + (2⁻¹ : ENNReal) • Measure.dirac true

def axisMeasure : Measure AxisSpace := gauss4.prod fairBool

/-! ### 1. Radial Gaussian integral and normalization -/

theorem integral_radial_gauss {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    (∫ r in Set.Ioi a, r * exp (-α * r ^ 2 / 2)) = α⁻¹ * exp (-α * a ^ 2 / 2) := by
  let F : ℝ → ℝ := fun r => -α⁻¹ * exp (-α * r ^ 2 / 2)
  have hderiv : ∀ r ∈ Set.Ioi a, HasDerivAt F (r * exp (-α * r ^ 2 / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -α * x ^ 2 / 2) (-α * r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      convert (hsq.const_mul (-α)).div_const 2 using 1
      ring
    convert (h1.exp).const_mul (-α⁻¹) using 1
    field_simp [hα.ne']
    ring
  have hcont : ContinuousWithinAt F (Set.Ici a) a :=
    Continuous.continuousWithinAt (by unfold F; fun_prop)
  have hnn : ∀ r ∈ Set.Ioi a, 0 ≤ r * exp (-α * r ^ 2 / 2) := fun r hr =>
    mul_nonneg (le_of_lt (lt_of_le_of_lt ha hr)) (exp_pos _).le
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun r : ℝ => -α * r ^ 2 / 2) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      convert Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -α / 2 < 0) hsq using 1
      ext r; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp hq).const_mul (-α⁻¹)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend

theorem integrableOn_radial_gauss {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => r * exp (-α * r ^ 2 / 2)) (Set.Ioi a) volume := by
  let F : ℝ → ℝ := fun r => -α⁻¹ * exp (-α * r ^ 2 / 2)
  have hderiv : ∀ r ∈ Set.Ioi a, HasDerivAt F (r * exp (-α * r ^ 2 / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -α * x ^ 2 / 2) (-α * r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      convert (hsq.const_mul (-α)).div_const 2 using 1
      ring
    convert (h1.exp).const_mul (-α⁻¹) using 1
    field_simp [hα.ne']
    ring
  have hcont : ContinuousWithinAt F (Set.Ici a) a :=
    Continuous.continuousWithinAt (by unfold F; fun_prop)
  have hnn : ∀ r ∈ Set.Ioi a, 0 ≤ r * exp (-α * r ^ 2 / 2) := fun r hr =>
    mul_nonneg (le_of_lt (lt_of_le_of_lt ha hr)) (exp_pos _).le
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun r : ℝ => -α * r ^ 2 / 2) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      convert Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -α / 2 < 0) hsq using 1
      ext r; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp hq).const_mul (-α⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend

theorem polar_radial_integral (g : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, gauss2Density p * g (normSq2 p)) =
      ∫ r in Set.Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) * g (r ^ 2) := by
  rw [← integral_comp_polarCoord_symm]
  have hsimp : (fun p : ℝ × ℝ =>
      p.1 • (gauss2Density (polarCoord.symm p) * g (normSq2 (polarCoord.symm p)))) =
      fun p : ℝ × ℝ => (fun r => r * exp (-r ^ 2 / 2) * g (r ^ 2)) p.1 *
        (fun _ : ℝ => (2 * π)⁻¹) p.2 := by
    funext p
    have hns : normSq2 (polarCoord.symm p) = p.1 ^ 2 := by
      simp only [normSq2, polarCoord_symm_apply]
      calc (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2
          = p.1 ^ 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    simp only [smul_eq_mul, gauss2Density, hns]
    ring
  rw [hsimp]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (f := fun r : ℝ => r * exp (-r ^ 2 / 2) * g (r ^ 2))
    (g := fun _ : ℝ => (2 * π)⁻¹)]
  rw [setIntegral_const, Measure.real, volume_Ioo]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [show π - -π = 2 * π by ring, ENNReal.toReal_ofReal hpi.le, smul_eq_mul,
    mul_inv_cancel₀ hpi.ne', mul_one]

theorem gauss2Density_nonneg (p : ℝ × ℝ) : 0 ≤ gauss2Density p := by
  unfold gauss2Density; positivity

theorem integrable_gauss2Density : Integrable gauss2Density volume := by
  have heq : gauss2Density = fun p : ℝ × ℝ =>
      ((2 * π)⁻¹ * exp (-(1 / 2 : ℝ) * p.1 ^ 2)) * exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
    funext p
    simp only [gauss2Density, normSq2]
    rw [show -(p.1 ^ 2 + p.2 ^ 2) / 2 = -(1 / 2 : ℝ) * p.1 ^ 2 + -(1 / 2 : ℝ) * p.2 ^ 2 by ring,
      exp_add]
    ring
  rw [heq, Measure.volume_eq_prod]
  have h1 : Integrable (fun x : ℝ => (2 * π)⁻¹ * exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have h2 : Integrable (fun y : ℝ => exp (-(1 / 2 : ℝ) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  exact h1.mul_prod h2

theorem integral_gauss2Density : (∫ p : ℝ × ℝ, gauss2Density p) = 1 := by
  have h := polar_radial_integral (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simpa using integral_radial_gauss (α := 1) (a := 0) (by norm_num) le_rfl

instance gauss2_isProbability : IsProbabilityMeasure gauss2 := by
  constructor
  rw [gauss2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_gauss2Density
    (Filter.Eventually.of_forall gauss2Density_nonneg)]
  rw [integral_gauss2Density, ENNReal.ofReal_one]

instance gauss4_isProbability : IsProbabilityMeasure gauss4 := by
  unfold gauss4; infer_instance

instance fairBool_isProbability : IsProbabilityMeasure fairBool := by
  constructor
  simp [fairBool, ENNReal.inv_two_add_inv_two]

instance axisMeasure_isProbability : IsProbabilityMeasure axisMeasure := by
  unfold axisMeasure; infer_instance

theorem gauss4_eq_withDensity :
    gauss4 = volume.withDensity (fun v : Gauss4Space =>
      ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * exp (-normSq4 v / 2))) := by
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [withDensity_apply _ (hs.prod ht), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod]
  · simp_rw [gauss2, withDensity_apply _ hs, withDensity_apply _ ht]
    have hsplit : ∀ p q : ℝ × ℝ,
        ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * exp (-normSq4 (p, q) / 2)) =
          ENNReal.ofReal (gauss2Density p) * ENNReal.ofReal (gauss2Density q) := by
      intro p q
      rw [← ENNReal.ofReal_mul (gauss2Density_nonneg p)]
      congr 1
      simp only [gauss2Density, normSq4]
      rw [show -(normSq2 p + normSq2 q) / 2 = -normSq2 p / 2 + -normSq2 q / 2 by ring, exp_add]
      ring
    simp_rw [hsplit]
    have hm1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (gauss2Density p) := by
      unfold gauss2Density normSq2; fun_prop
    simp_rw [lintegral_const_mul _ hm1]
    rw [lintegral_mul_const _ hm1]
  · exact (show Measurable (fun v : Gauss4Space =>
      ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * exp (-normSq4 v / 2))) by
      unfold normSq4 normSq2; fun_prop).aemeasurable

theorem integral_gauss2_radial (g : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, g (normSq2 p) ∂gauss2) =
      ∫ r in Set.Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) * g (r ^ 2) := by
  rw [gauss2, integral_withDensity_eq_integral_toReal_smul
    (by unfold gauss2Density normSq2; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun p : ℝ × ℝ => (ENNReal.ofReal (gauss2Density p)).toReal • g (normSq2 p)) =
      fun p => gauss2Density p * g (normSq2 p) := by
    funext p
    rw [ENNReal.toReal_ofReal (gauss2Density_nonneg p), smul_eq_mul]
  rw [hcongr]
  exact polar_radial_integral g

/-! ### 2. Explicit Bloch direction `blochDir` and `SU(2)` matrix `blochUnit` -/

def blochDir (v : AxisSpace) : Fin 3 → ℝ :=
  if normSq4 v.1 = 0 then
    if v.2 then ![0, 0, -1] else ![0, 0, 1]
  else
    ![2 * (v.1.1.1 * v.1.2.1 + v.1.1.2 * v.1.2.2) / normSq4 v.1,
      2 * (v.1.1.1 * v.1.2.2 - v.1.1.2 * v.1.2.1) / normSq4 v.1,
      (normSq2 v.1.1 - normSq2 v.1.2) / normSq4 v.1]

theorem blochDir_unit (v : AxisSpace) :
    (blochDir v 0) ^ 2 + (blochDir v 1) ^ 2 + (blochDir v 2) ^ 2 = 1 := by
  unfold blochDir
  split_ifs with h1 h2
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    field_simp [h1]
    unfold normSq4 normSq2
    ring

theorem blochDir_support (b : Fin 3 → ℝ) (v : AxisSpace) :
    |dot3 b (blochDir v)| ≤ radius b := by
  have hsq : dot3 b (blochDir v) ^ 2 ≤
      (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) *
        (blochDir v 0 ^ 2 + blochDir v 1 ^ 2 + blochDir v 2 ^ 2) := by
    unfold dot3
    rw [Fin.sum_univ_three]
    nlinarith [sq_nonneg (b 0 * blochDir v 1 - b 1 * blochDir v 0),
               sq_nonneg (b 0 * blochDir v 2 - b 2 * blochDir v 0),
               sq_nonneg (b 1 * blochDir v 2 - b 2 * blochDir v 1)]
  rw [blochDir_unit v, mul_one] at hsq
  have hrad : radius b ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 := by
    unfold radius
    rw [Fin.sum_univ_three]
    exact Real.sq_sqrt (by positivity)
  rw [← hrad] at hsq
  have hnn : 0 ≤ radius b := Real.sqrt_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

theorem blochDir_measurable : Measurable blochDir := by
  rw [measurable_pi_iff]
  intro i
  have hm0 : Measurable (fun v : AxisSpace => normSq4 v.1) := by
    unfold normSq4 normSq2; fun_prop
  have hs : MeasurableSet {v : AxisSpace | normSq4 v.1 = 0} :=
    hm0 (measurableSet_singleton 0)
  have hb : MeasurableSet {v : AxisSpace | v.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  fin_cases i
  · change Measurable (fun v : AxisSpace => blochDir v 0)
    have heq : (fun v : AxisSpace => blochDir v 0) = fun v =>
        if normSq4 v.1 = 0 then (0 : ℝ)
        else 2 * (v.1.1.1 * v.1.2.1 + v.1.1.2 * v.1.2.2) / normSq4 v.1 := by
      funext v; unfold blochDir; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hs measurable_const (by unfold normSq4 normSq2; fun_prop)
  · change Measurable (fun v : AxisSpace => blochDir v 1)
    have heq : (fun v : AxisSpace => blochDir v 1) = fun v =>
        if normSq4 v.1 = 0 then (0 : ℝ)
        else 2 * (v.1.1.1 * v.1.2.2 - v.1.1.2 * v.1.2.1) / normSq4 v.1 := by
      funext v; unfold blochDir; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hs measurable_const (by unfold normSq4 normSq2; fun_prop)
  · change Measurable (fun v : AxisSpace => blochDir v 2)
    have heq : (fun v : AxisSpace => blochDir v 2) = fun v =>
        if normSq4 v.1 = 0 then (if v.2 = true then (-1 : ℝ) else 1)
        else (normSq2 v.1.1 - normSq2 v.1.2) / normSq4 v.1 := by
      funext v; unfold blochDir; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite hs (Measurable.ite hb measurable_const measurable_const)
      (by unfold normSq4 normSq2; fun_prop)

def blochMat (v : AxisSpace) : Mat Qubit :=
  if normSq4 v.1 = 0 then
    if v.2 then pauli 1 else 1
  else
    let r : ℂ := ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ)
    let u0 : ℂ := ((v.1.1.1 : ℂ) + (v.1.1.2 : ℂ) * Complex.I) / r
    let u1 : ℂ := ((v.1.2.1 : ℂ) + (v.1.2.2 : ℂ) * Complex.I) / r
    !![star u0, star u1; -u1, u0]

theorem blochMat_mem_unitary (v : AxisSpace) : blochMat v ∈ unitary (Mat Qubit) := by
  unfold blochMat
  split_ifs with h1 h2
  · constructor <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply]
  · exact one_mem _
  · have hpos : 0 < normSq4 v.1 := by
      have hnn : 0 ≤ normSq4 v.1 := by unfold normSq4 normSq2; positivity
      exact lt_of_le_of_ne hnn (Ne.symm h1)
    have hr : Real.sqrt (normSq4 v.1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hrc : ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hsq : ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ) * ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ) =
        (normSq4 v.1 : ℂ) := by
      rw [← sq]; norm_cast; exact Real.sq_sqrt hpos.le
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply,
          Complex.conj_ofReal]
      · field_simp [hrc]; rw [hsq]
        simp only [normSq4, normSq2, Complex.ofReal_add, Complex.ofReal_pow]
        ring_nf; simp [Complex.I_sq]; ring
      · field_simp [hrc]; ring
      · field_simp [hrc]; ring
      · field_simp [hrc]; rw [hsq]
        simp only [normSq4, normSq2, Complex.ofReal_add, Complex.ofReal_pow]
        ring_nf; simp [Complex.I_sq]; ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply,
          Complex.conj_ofReal]
      · field_simp [hrc]; rw [hsq]
        simp only [normSq4, normSq2, Complex.ofReal_add, Complex.ofReal_pow]
        ring_nf; simp [Complex.I_sq]; ring
      · field_simp [hrc]; ring
      · field_simp [hrc]; ring
      · field_simp [hrc]; rw [hsq]
        simp only [normSq4, normSq2, Complex.ofReal_add, Complex.ofReal_pow]
        ring_nf; simp [Complex.I_sq]; ring

def blochUnit (v : AxisSpace) : Gate Qubit := ⟨blochMat v, blochMat_mem_unitary v⟩

theorem blochUnit_measurable : Measurable blochUnit := by
  apply measurable_gate_of_entries
  intro i j
  have hs : MeasurableSet {v : AxisSpace | normSq4 v.1 = 0} :=
    (show Measurable (fun v : AxisSpace => normSq4 v.1) by unfold normSq4 normSq2; fun_prop)
      (measurableSet_singleton 0)
  have hb : MeasurableSet {v : AxisSpace | v.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hfun : (fun v : AxisSpace => (blochUnit v).val i j) = fun v =>
      if normSq4 v.1 = 0 then (if v.2 = true then pauli 1 i j else (1 : Mat Qubit) i j)
      else
        let r : ℂ := ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ)
        let u0 : ℂ := ((v.1.1.1 : ℂ) + (v.1.1.2 : ℂ) * Complex.I) / r
        let u1 : ℂ := ((v.1.2.1 : ℂ) + (v.1.2.2 : ℂ) * Complex.I) / r
        (!![star u0, star u1; -u1, u0] : Mat Qubit) i j := by
    funext v; unfold blochUnit blochMat; split_ifs <;> simp
  rw [hfun]
  refine Measurable.ite hs (Measurable.ite hb measurable_const measurable_const) ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.of_apply, Complex.conj_ofReal, normSq4, normSq2] <;>
    fun_prop

theorem blochUnit_conjugate_Z (v : AxisSpace) :
    conjugate (blochUnit v) (pauli 3) =
      (blochDir v 0 : ℂ) • pauli 1 + (blochDir v 1 : ℂ) • pauli 2 +
        (blochDir v 2 : ℂ) • pauli 3 := by
  ext i j
  unfold conjugate blochUnit blochMat blochDir
  split_ifs with h1 h2
  · fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · have hpos : 0 < normSq4 v.1 := by
      have hnn : 0 ≤ normSq4 v.1 := by unfold normSq4 normSq2; positivity
      exact lt_of_le_of_ne hnn (Ne.symm h1)
    have hr : Real.sqrt (normSq4 v.1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hrc : ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hnc : (normSq4 v.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
    have hsq : ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ) * ((Real.sqrt (normSq4 v.1) : ℝ) : ℂ) =
        (normSq4 v.1 : ℂ) := by
      rw [← sq]; norm_cast; exact Real.sq_sqrt hpos.le
    fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      field_simp [hrc, hnc] <;>
      rw [hsq] <;>
      simp only [normSq4, normSq2, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### 3. `SU(2)` measure-preserving action on `Gauss4Space` -/

def su2Linear (a0 a1 b0 b1 : ℝ) : Gauss4Space →ₗ[ℝ] Gauss4Space where
  toFun v :=
    ((a0 * v.1.1 - a1 * v.1.2 + b0 * v.2.1 - b1 * v.2.2,
      a0 * v.1.2 + a1 * v.1.1 + b0 * v.2.2 + b1 * v.2.1),
     (-b0 * v.1.1 - b1 * v.1.2 + a0 * v.2.1 + a1 * v.2.2,
      -b0 * v.1.2 + b1 * v.1.1 + a0 * v.2.2 - a1 * v.2.1))
  map_add' _ _ := by apply Prod.ext <;> apply Prod.ext <;> simp <;> ring
  map_smul' _ _ := by apply Prod.ext <;> apply Prod.ext <;> simp <;> ring

def su2Equiv (a0 a1 b0 b1 : ℝ) (hu : a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 = 1) :
    Gauss4Space ≃ₗ[ℝ] Gauss4Space :=
  LinearEquiv.ofLinear (su2Linear a0 a1 b0 b1) (su2Linear a0 (-a1) (-b0) (-b1))
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, su2Linear, LinearMap.coe_mk,
        AddHom.coe_mk]
      apply Prod.ext <;> apply Prod.ext <;> dsimp only
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.1.1 := by ring
          _ = v.1.1 := by rw [hu, one_mul]
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.1.2 := by ring
          _ = v.1.2 := by rw [hu, one_mul]
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.2.1 := by ring
          _ = v.2.1 := by rw [hu, one_mul]
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.2.2 := by ring
          _ = v.2.2 := by rw [hu, one_mul])
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, su2Linear, LinearMap.coe_mk,
        AddHom.coe_mk]
      apply Prod.ext <;> apply Prod.ext <;> dsimp only
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.1.1 := by ring
          _ = v.1.1 := by rw [hu, one_mul]
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.1.2 := by ring
          _ = v.1.2 := by rw [hu, one_mul]
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.2.1 := by ring
          _ = v.2.1 := by rw [hu, one_mul]
      · calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * v.2.2 := by ring
          _ = v.2.2 := by rw [hu, one_mul])

theorem su2Equiv_normSq4 (a0 a1 b0 b1 : ℝ) (hu : a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 = 1)
    (v : Gauss4Space) : normSq4 (su2Equiv a0 a1 b0 b1 hu v) = normSq4 v := by
  have hval : su2Equiv a0 a1 b0 b1 hu v = su2Linear a0 a1 b0 b1 v := rfl
  rw [hval]
  simp only [su2Linear, LinearMap.coe_mk, AddHom.coe_mk, normSq4, normSq2]
  calc _ = (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2) * (v.1.1 ^ 2 + v.1.2 ^ 2 + (v.2.1 ^ 2 + v.2.2 ^ 2)) := by
        ring
    _ = v.1.1 ^ 2 + v.1.2 ^ 2 + (v.2.1 ^ 2 + v.2.2 ^ 2) := by rw [hu, one_mul]

def axisToFin4 : Gauss4Space ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v.1.1, v.1.2, v.2.1, v.2.2]
  invFun f := ((f 0, f 1), (f 2, f 3))
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem su2Equiv_abs_det (a0 a1 b0 b1 : ℝ) (hu : a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 = 1) :
    |LinearMap.det (su2Equiv a0 a1 b0 b1 hu).symm.toLinearMap| = 1 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    axisToFin4.toLinearMap.comp
      ((su2Equiv a0 a1 b0 b1 hu).symm.toLinearMap.comp axisToFin4.symm.toLinearMap)
  have hdet : LinearMap.det (su2Equiv a0 a1 b0 b1 hu).symm.toLinearMap = LinearMap.det L := by
    simpa [L] using (LinearMap.det_conj (su2Equiv a0 a1 b0 b1 hu).symm.toLinearMap axisToFin4).symm
  rw [hdet, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) L
  have hmat : A = !![a0, a1, -b0, b1;
                     -a1, a0, -b1, -b0;
                     b0, b1, a0, -a1;
                     -b1, b0, a1, a0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, L, axisToFin4, su2Equiv, su2Linear, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  have horth : Aᵀ * A = 1 := by
    rw [hmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
      linarith [hu]
  have hsq : A.det ^ 2 = 1 := by
    calc A.det ^ 2 = Aᵀ.det * A.det := by rw [Matrix.det_transpose, sq]
      _ = (Aᵀ * A).det := (Matrix.det_mul Aᵀ A).symm
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).det := by rw [horth]
      _ = 1 := Matrix.det_one
  have h1 : A.det = 1 ∨ A.det = -1 := sq_eq_one_iff.mp hsq
  rcases h1 with h | h <;> simp [A, h]

theorem volume_prod_isAddLeftInvariant {α β : Type*} [AddGroup α] [AddGroup β]
    [MeasureSpace α] [MeasureSpace β] [SigmaFinite (volume : Measure α)]
    [SigmaFinite (volume : Measure β)] [MeasurableAdd₂ α] [MeasurableAdd₂ β]
    [(volume : Measure α).IsAddLeftInvariant] [(volume : Measure β).IsAddLeftInvariant] :
    (volume : Measure (α × β)).IsAddLeftInvariant := by
  constructor
  intro g
  rw [Measure.volume_eq_prod]
  have h1 := measurePreserving_add_left (volume : Measure α) g.1
  have h2 := measurePreserving_add_left (volume : Measure β) g.2
  exact (h1.prod h2).map_eq

theorem su2Equiv_measurePreserving (a0 a1 b0 b1 : ℝ)
    (hu : a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 = 1) :
    MeasurePreserving (su2Equiv a0 a1 b0 b1 hu) gauss4 gauss4 := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  haveI : (volume : Measure Gauss4Space).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  haveI : (volume : Measure Gauss4Space).IsAddHaarMeasure := ⟨⟩
  let f := su2Equiv a0 a1 b0 b1 hu
  have hmeas : Measurable f := f.toContinuousLinearEquiv.continuous.measurable
  have hvol : MeasurePreserving f volume volume := by
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv volume f s,
      su2Equiv_abs_det a0 a1 b0 b1 hu]
    simp
  rw [gauss4_eq_withDensity]
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hpre : ∫⁻ v in f ⁻¹' s,
      ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * exp (-normSq4 v / 2)) ∂volume =
      ∫⁻ v in f ⁻¹' s,
      ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * exp (-normSq4 (f v) / 2)) ∂volume := by
    apply setLIntegral_congr_fun (hmeas hs)
    exact Filter.Eventually.of_forall fun v _ => by rw [su2Equiv_normSq4 a0 a1 b0 b1 hu v]
  rw [hpre]
  exact hvol.setLIntegral_comp_preimage_emb
    f.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun v => ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * exp (-normSq4 v / 2))) s

/-! ### 4. Antipodal flip -/

def blochFlip : AxisSpace → AxisSpace :=
  fun v => (((-v.1.2.1, v.1.2.2), (v.1.1.1, -v.1.1.2)), !v.2)

private def pairToFin2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem gauss2_neg_snd_mp :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) gauss2 gauss2 := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := ⟨⟩
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)
  have heq : (fun p : ℝ × ℝ => (p.1, -p.2)) = e := rfl
  rw [heq]
  have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hv : MeasurePreserving e volume volume := by
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.addHaar_preimage_linearEquiv volume e s]
    have hdet : LinearMap.det (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -1 := by
      let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        pairToFin2.toLinearMap.comp (e.symm.toLinearMap.comp pairToFin2.symm.toLinearMap)
      have hconj : LinearMap.det e.symm.toLinearMap = LinearMap.det L := by
        simpa [L] using (LinearMap.det_conj e.symm.toLinearMap pairToFin2).symm
      rw [show (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = e.symm.toLinearMap from rfl,
        hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
      have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) L =
          !![1, 0; 0, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [L, pairToFin2, e, LinearMap.toMatrix_apply, Pi.basisFun_apply,
            LinearEquiv.prodCongr_symm]
      rw [hmat, Matrix.det_fin_two]; norm_num
    rw [hdet]; simp
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, gauss2, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hcongr : ∀ p : ℝ × ℝ, gauss2Density p = gauss2Density (e p) := fun p => by
    simp [gauss2Density, normSq2, e]
  have h1 := hv.setLIntegral_comp_preimage_emb
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun p => ENNReal.ofReal (gauss2Density p)) s
  convert h1 using 1
  apply setLIntegral_congr_fun (hm hs)
  exact Filter.Eventually.of_forall fun p _ => by rw [hcongr p]

theorem gauss2_neg_fst_mp :
    MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) gauss2 gauss2 := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := ⟨⟩
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.prodCongr (LinearEquiv.neg ℝ) (LinearEquiv.refl ℝ ℝ)
  have heq : (fun p : ℝ × ℝ => (-p.1, p.2)) = e := rfl
  rw [heq]
  have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hv : MeasurePreserving e volume volume := by
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.addHaar_preimage_linearEquiv volume e s]
    have hdet : LinearMap.det (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -1 := by
      let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        pairToFin2.toLinearMap.comp (e.symm.toLinearMap.comp pairToFin2.symm.toLinearMap)
      have hconj : LinearMap.det e.symm.toLinearMap = LinearMap.det L := by
        simpa [L] using (LinearMap.det_conj e.symm.toLinearMap pairToFin2).symm
      rw [show (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = e.symm.toLinearMap from rfl,
        hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
      have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) L =
          !![-1, 0; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [L, pairToFin2, e, LinearMap.toMatrix_apply, Pi.basisFun_apply,
            LinearEquiv.prodCongr_symm]
      rw [hmat, Matrix.det_fin_two]; norm_num
    rw [hdet]; simp
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, gauss2, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hcongr : ∀ p : ℝ × ℝ, gauss2Density p = gauss2Density (e p) := fun p => by
    simp [gauss2Density, normSq2, e]
  have h1 := hv.setLIntegral_comp_preimage_emb
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun p => ENNReal.ofReal (gauss2Density p)) s
  convert h1 using 1
  apply setLIntegral_congr_fun (hm hs)
  exact Filter.Eventually.of_forall fun p _ => by rw [hcongr p]

theorem fairBool_not_mp : MeasurePreserving not fairBool fairBool := by
  refine ⟨measurable_of_finite _, ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
  simp only [fairBool, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator_apply, Set.mem_preimage, Bool.not_false, Bool.not_true, Pi.one_apply, smul_eq_mul]
  by_cases h1 : false ∈ s <;> by_cases h2 : true ∈ s <;> simp [h1, h2, add_comm]

theorem blochFlip_measurePreserving : MeasurePreserving blochFlip axisMeasure axisMeasure := by
  have h4 : MeasurePreserving (fun v : Gauss4Space => ((-v.2.1, v.2.2), (v.1.1, -v.1.2)))
      gauss4 gauss4 :=
    (Measure.measurePreserving_swap (μ := gauss2) (ν := gauss2)).comp
      (gauss2_neg_snd_mp.prod gauss2_neg_fst_mp)
  exact h4.prod fairBool_not_mp

theorem blochFlip_antipodal (b : Fin 3 → ℝ) (v : AxisSpace) :
    dot3 b (blochDir (blochFlip v)) = -dot3 b (blochDir v) := by
  have hns : normSq4 (blochFlip v).1 = normSq4 v.1 := by
    simp [blochFlip, normSq4, normSq2]; ring
  unfold blochDir dot3
  rw [hns]
  by_cases h1 : normSq4 v.1 = 0
  · rw [if_pos h1, if_pos h1]
    cases hv : v.2 <;>
      simp [blochFlip, hv, Fin.sum_univ_three]
  · rw [if_neg h1, if_neg h1]
    simp only [blochFlip, normSq2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
    ring

/-! ### 5. Uniform 1D projection and concrete `AxisLaw` -/

theorem gauss2_zero_eq_zero : gauss2 ({0} : Set (ℝ × ℝ)) = 0 := by
  rw [gauss2, withDensity_apply _ (measurableSet_singleton _)]
  have hvol0 : (volume : Measure (ℝ × ℝ)) {0} = 0 := by simp
  rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]

theorem gauss4_axis_zero_eq_zero :
    gauss4 {v : Gauss4Space | normSq2 v.1 = 0 ∨ normSq2 v.2 = 0} = 0 := by
  have hsub : {v : Gauss4Space | normSq2 v.1 = 0 ∨ normSq2 v.2 = 0} ⊆
      ({(0 : ℝ × ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ × ℝ)}) := by
    intro v hv
    rcases hv with h | h
    · left
      simp only [normSq2] at h
      have h1 : v.1.1 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
      have h2 : v.1.2 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
      exact ⟨by ext <;> assumption, trivial⟩
    · right
      simp only [normSq2] at h
      have h1 : v.2.1 = 0 := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
      have h2 : v.2.2 = 0 := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
      exact ⟨trivial, by ext <;> assumption⟩
  refine measure_mono_null hsub ?_
  refine measure_union_null ?_ ?_ <;>
    simp [gauss4, Measure.prod_prod, gauss2_zero_eq_zero]

theorem gauss4_ratio_gt (c : ℝ) (hc : 0 ≤ c) :
    gauss4.real {v : Gauss4Space | c * normSq2 v.1 < normSq2 v.2} = (1 + c)⁻¹ := by
  let S : Set Gauss4Space := {v | c * normSq2 v.1 < normSq2 v.2}
  have hS : MeasurableSet S := by
    have hm : Measurable (fun v : Gauss4Space => normSq2 v.2 - c * normSq2 v.1) := by
      unfold normSq2; fun_prop
    have heq : S = (fun v : Gauss4Space => normSq2 v.2 - c * normSq2 v.1) ⁻¹' Set.Ioi 0 := by
      ext v; simp [S, sub_pos]
    rw [heq]; exact hm measurableSet_Ioi
  have hint : Integrable (S.indicator (1 : Gauss4Space → ℝ)) gauss4 :=
    (integrable_const (1 : ℝ)).indicator hS
  have hmeas_int : gauss4.real S = ∫ v, S.indicator (1 : Gauss4Space → ℝ) v ∂gauss4 := by
    rw [integral_indicator_one hS]
  rw [hmeas_int, gauss4, integral_prod _ hint]
  have hinner (p : ℝ × ℝ) :
      (∫ q : ℝ × ℝ, S.indicator (1 : Gauss4Space → ℝ) (p, q) ∂gauss2) =
        exp (-c * normSq2 p / 2) := by
    let a : ℝ := Real.sqrt (c * normSq2 p)
    have hann : 0 ≤ a := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = c * normSq2 p := Real.sq_sqrt (mul_nonneg hc (by unfold normSq2; positivity))
    let g : ℝ → ℝ := fun s => if c * normSq2 p < s then 1 else 0
    have hfun : (fun q : ℝ × ℝ => S.indicator (1 : Gauss4Space → ℝ) (p, q)) =
        fun q => g (normSq2 q) := by
      funext q; simp [S, g, Set.indicator_apply]
    rw [hfun, integral_gauss2_radial g]
    have hcongr : Set.EqOn (fun r : ℝ => r * exp (-r ^ 2 / 2) * g (r ^ 2))
        ((Set.Ioi a).indicator (fun r : ℝ => r * exp (-r ^ 2 / 2))) (Set.Ioi (0 : ℝ)) := by
      intro r hr
      have hrpos : 0 < r := hr
      have hiff : c * normSq2 p < r ^ 2 ↔ a < r := by
        rw [← ha_sq]
        constructor
        · intro hlt
          rw [← Real.sqrt_sq hrpos.le, ← Real.sqrt_sq hann]
          exact Real.sqrt_lt_sqrt (sq_nonneg a) hlt
        · intro hlt
          exact sq_lt_sq' (by linarith) hlt
      simp [g, Set.indicator_apply, hiff]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioi]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi a = Set.Ioi a := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi]; constructor
      · exact fun h => h.2
      · intro h; exact ⟨lt_of_le_of_lt hann h, h⟩
    rw [hinter]
    have hval := integral_radial_gauss (α := 1) (a := a) (by norm_num) hann
    simp only [one_mul, inv_one, neg_mul] at hval
    rw [hval, ha_sq]
    congr 1; ring
  simp_rw [hinner]
  rw [integral_gauss2_radial (fun s => exp (-c * s / 2))]
  have hfun2 : (fun r : ℝ => r * exp (-r ^ 2 / 2) * exp (-c * r ^ 2 / 2)) =
      fun r => r * exp (-(1 + c) * r ^ 2 / 2) := by
    funext r
    rw [mul_assoc, ← exp_add]
    congr 2; ring
  rw [hfun2]
  have hval := integral_radial_gauss (α := 1 + c) (a := 0) (by linarith) le_rfl
  simpa using hval

theorem z_coord_interval_eq (l u : ℝ) (hle : l ≤ u) :
    gauss4.real {v : Gauss4Space | normSq4 v ≠ 0 ∧
      l < (normSq2 v.1 - normSq2 v.2) / normSq4 v ∧
      (normSq2 v.1 - normSq2 v.2) / normSq4 v < u} =
      max 0 (min u 1 - max l (-1)) / 2 := by
  let S : Set Gauss4Space := {v | normSq4 v ≠ 0 ∧
      l < (normSq2 v.1 - normSq2 v.2) / normSq4 v ∧
      (normSq2 v.1 - normSq2 v.2) / normSq4 v < u}
  change gauss4.real S = max 0 (min u 1 - max l (-1)) / 2
  by_cases hu1 : u ≤ -1
  · have hemp : S = ∅ := by
      ext v; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hne _
      have hpos : 0 < normSq4 v := lt_of_le_of_ne (by unfold normSq4 normSq2; positivity) (Ne.symm hne)
      rw [le_div_iff₀ hpos]
      have h1 : 0 ≤ normSq2 v.1 := by unfold normSq2; positivity
      have h2 : 0 ≤ normSq2 v.2 := by unfold normSq2; positivity
      unfold normSq4; nlinarith
    have hmax : min u 1 - max l (-1) ≤ 0 := by
      have : min u 1 ≤ -1 := le_trans (min_le_left _ _) hu1
      have : -1 ≤ max l (-1) := le_max_right _ _
      linarith
    rw [hemp, measureReal_empty, max_eq_left hmax, zero_div]
  by_cases hl1 : 1 ≤ l
  · have hemp : S = ∅ := by
      ext v; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hne hlt
      have hpos : 0 < normSq4 v := lt_of_le_of_ne (by unfold normSq4 normSq2; positivity) (Ne.symm hne)
      rw [lt_div_iff₀ hpos] at hlt
      have h1 : 0 ≤ normSq2 v.1 := by unfold normSq2; positivity
      have h2 : 0 ≤ normSq2 v.2 := by unfold normSq2; positivity
      unfold normSq4 at hlt; nlinarith
    have hmax : min u 1 - max l (-1) ≤ 0 := by
      have : min u 1 ≤ 1 := min_le_right _ _
      have : 1 ≤ max l (-1) := le_trans hl1 (le_max_left _ _)
      linarith
    rw [hemp, measureReal_empty, max_eq_left hmax, zero_div]
  push_neg at hu1 hl1
  let l' : ℝ := max l (-1)
  let u' : ℝ := min u 1
  have hl'ge : -1 ≤ l' := le_max_right _ _
  have hl'lt : l' < 1 := max_lt hl1 (by norm_num)
  have hu'gt : -1 < u' := lt_min hu1 (by norm_num)
  have hu'le : u' ≤ 1 := min_le_right _ _
  have hlu' : l' ≤ u' := le_min (max_le hle (le_of_lt hu1)) (le_of_lt hl'lt)
  rw [max_eq_right (sub_nonneg.mpr hlu')]
  let N : Set Gauss4Space := {v | normSq2 v.1 = 0 ∨ normSq2 v.2 = 0}
  have hN0 : gauss4 N = 0 := gauss4_axis_zero_eq_zero
  have hmeq (T : Set Gauss4Space) (h : ∀ v, v ∉ N → (v ∈ S ↔ v ∈ T)) :
      gauss4.real S = gauss4.real T := by
    unfold Measure.real
    congr 1
    apply measure_congr
    filter_upwards [compl_mem_ae_iff.mpr hN0] with v hv
    exact propext (h v hv)
  let c1 : ℝ := (1 - u') / (1 + u')
  have hc1nn : 0 ≤ c1 := div_nonneg (by linarith) (by linarith)
  have h1c1 : (1 + c1)⁻¹ = (1 + u') / 2 := by
    have hpos : (0 : ℝ) < 1 + u' := by linarith
    dsimp [c1]; field_simp [hpos.ne']; ring
  by_cases hl'eq : l' = -1
  · have hl_le : l ≤ -1 := by
      have : l ≤ l' := le_max_left _ _
      linarith
    let A : Set Gauss4Space := {v | c1 * normSq2 v.1 < normSq2 v.2}
    rw [hmeq A]
    · rw [gauss4_ratio_gt c1 hc1nn, h1c1, hl'eq]; ring
    · intro v hN
      have h1pos : 0 < normSq2 v.1 :=
        lt_of_le_of_ne (by unfold normSq2; positivity) (fun h => hN (Or.inl h.symm))
      have h2pos : 0 < normSq2 v.2 :=
        lt_of_le_of_ne (by unfold normSq2; positivity) (fun h => hN (Or.inr h.symm))
      have h4pos : 0 < normSq4 v := by unfold normSq4; linarith
      simp only [S, A, Set.mem_setOf_eq]
      constructor
      · intro hv
        have hlt2 : (normSq2 v.1 - normSq2 v.2) / normSq4 v < u' := by
          refine lt_min hv.2.2 ?_
          rw [div_lt_iff₀ h4pos]; unfold normSq4; linarith
        rw [div_lt_iff₀ h4pos] at hlt2
        unfold normSq4 at hlt2
        dsimp [c1]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + u')]
        linarith
      · intro hA
        refine ⟨h4pos.ne', ?_, ?_⟩
        · rw [lt_div_iff₀ h4pos]; unfold normSq4; nlinarith
        · have hlt2 : (normSq2 v.1 - normSq2 v.2) / normSq4 v < u' := by
            rw [div_lt_iff₀ h4pos]; unfold normSq4
            dsimp [c1] at hA
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + u')] at hA
            linarith
          exact lt_of_lt_of_le hlt2 (min_le_left _ _)
  · have hl'gt : -1 < l' := lt_of_le_of_ne hl'ge (Ne.symm hl'eq)
    have hl_eq : l' = l := by
      rcases max_choice l (-1) with h | h
      · exact h
      · exact (hl'eq h).elim
    let c2 : ℝ := (1 - l') / (1 + l')
    have hc2nn : 0 ≤ c2 := div_nonneg (by linarith) (by linarith)
    have hc12 : c1 ≤ c2 := by
      dsimp [c1, c2]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h1c2 : (1 + c2)⁻¹ = (1 + l') / 2 := by
      have hpos : (0 : ℝ) < 1 + l' := by linarith
      dsimp [c2]; field_simp [hpos.ne']; ring
    let A1 : Set Gauss4Space := {v | c1 * normSq2 v.1 < normSq2 v.2}
    let A2 : Set Gauss4Space := {v | c2 * normSq2 v.1 < normSq2 v.2}
    have hA2sub : A2 ⊆ A1 := by
      intro v hv
      have h1nn : 0 ≤ normSq2 v.1 := by unfold normSq2; positivity
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc12 h1nn) hv
    have hA2meas : MeasurableSet A2 := by
      have hm : Measurable (fun v : Gauss4Space => normSq2 v.2 - c2 * normSq2 v.1) := by
        unfold normSq2; fun_prop
      have heq : A2 = (fun v : Gauss4Space => normSq2 v.2 - c2 * normSq2 v.1) ⁻¹' Set.Ioi 0 := by
        ext v; simp [A2, sub_pos]
      rw [heq]; exact hm measurableSet_Ioi
    -- Note boundary {c2 * normSq2 v.1 = normSq2 v.2} also has measure 0:
    let B2 : Set Gauss4Space := {v | c2 * normSq2 v.1 = normSq2 v.2}
    have hB2_zero : gauss4 B2 = 0 := by
      have hB2m : MeasurableSet B2 := by
        have hm : Measurable (fun v : Gauss4Space => normSq2 v.2 - c2 * normSq2 v.1) := by
          unfold normSq2; fun_prop
        have heq : B2 = (fun v : Gauss4Space => normSq2 v.2 - c2 * normSq2 v.1) ⁻¹' {0} := by
          ext v; simp only [B2, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
            sub_eq_zero]; exact eq_comm
        rw [heq]; exact hm (measurableSet_singleton 0)
      have hintB : Integrable (B2.indicator (1 : Gauss4Space → ℝ)) gauss4 :=
        (integrable_const (1 : ℝ)).indicator hB2m
      have hreal0 : gauss4.real B2 = 0 := by
        rw [← integral_indicator_one hB2m, gauss4, integral_prod _ hintB]
        have hin (p : ℝ × ℝ) : (∫ q : ℝ × ℝ, B2.indicator (1 : Gauss4Space → ℝ) (p, q) ∂gauss2) = 0 := by
          let g : ℝ → ℝ := fun s => if c2 * normSq2 p = s then 1 else 0
          have hfun : (fun q : ℝ × ℝ => B2.indicator (1 : Gauss4Space → ℝ) (p, q)) =
              fun q => g (normSq2 q) := by
            funext q; simp [B2, g, Set.indicator_apply]
          rw [hfun, integral_gauss2_radial g]
          apply setIntegral_eq_zero_of_ae_eq_zero
          have hpt : (volume : Measure ℝ) {Real.sqrt (c2 * normSq2 p)} = 0 := by simp
          filter_upwards [compl_mem_ae_iff.mpr hpt] with r hr hrpos
          have hne : c2 * normSq2 p ≠ r ^ 2 := by
            intro heq
            exact hr (by rw [Set.mem_singleton_iff, heq, Real.sqrt_sq (le_of_lt hrpos)])
          simp [g, hne]
        simp [hin]
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
    have hmeq2 : gauss4.real S = gauss4.real (A1 \ A2) := by
      unfold Measure.real; congr 1; apply measure_congr
      have hNB0 : gauss4 (N ∪ B2) = 0 := measure_union_null hN0 hB2_zero
      filter_upwards [compl_mem_ae_iff.mpr hNB0] with v hv
      have hN : v ∉ N := fun h => hv (Or.inl h)
      have hB : v ∉ B2 := fun h => hv (Or.inr h)
      have h1pos : 0 < normSq2 v.1 :=
        lt_of_le_of_ne (by unfold normSq2; positivity) (fun h => hN (Or.inl h.symm))
      have h2pos : 0 < normSq2 v.2 :=
        lt_of_le_of_ne (by unfold normSq2; positivity) (fun h => hN (Or.inr h.symm))
      have h4pos : 0 < normSq4 v := by unfold normSq4; linarith
      apply propext
      simp only [S, A1, A2, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · intro hvS
        have hlt2 : (normSq2 v.1 - normSq2 v.2) / normSq4 v < u' := by
          refine lt_min hvS.2.2 ?_
          rw [div_lt_iff₀ h4pos]; unfold normSq4; linarith
        rw [div_lt_iff₀ h4pos] at hlt2
        have hlt1 := hvS.2.1
        rw [← hl_eq, lt_div_iff₀ h4pos] at hlt1
        unfold normSq4 at hlt1 hlt2
        refine ⟨?_, ?_⟩
        · show c1 * normSq2 v.1 < normSq2 v.2
          dsimp [c1]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + u')]; linarith
        · show ¬(c2 * normSq2 v.1 < normSq2 v.2)
          rw [not_lt]; dsimp [c2]; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + l')]; linarith
      · rintro ⟨hA1, hA2⟩
        change c1 * normSq2 v.1 < normSq2 v.2 at hA1
        change ¬(c2 * normSq2 v.1 < normSq2 v.2) at hA2
        rw [not_lt] at hA2
        have hA2lt : normSq2 v.2 < c2 * normSq2 v.1 :=
          lt_of_le_of_ne hA2 (fun h => hB h.symm)
        refine ⟨h4pos.ne', ?_, ?_⟩
        · rw [← hl_eq, lt_div_iff₀ h4pos]; unfold normSq4
          dsimp [c2] at hA2lt
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + l')] at hA2lt
          linarith
        · have hlt2 : (normSq2 v.1 - normSq2 v.2) / normSq4 v < u' := by
            rw [div_lt_iff₀ h4pos]; unfold normSq4
            dsimp [c1] at hA1
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + u')] at hA1
            linarith
          exact lt_of_lt_of_le hlt2 (min_le_left _ _)
    rw [hmeq2, measureReal_diff hA2sub hA2meas, gauss4_ratio_gt c1 hc1nn,
      gauss4_ratio_gt c2 hc2nn, h1c1, h1c2]
    ring

theorem exists_su2_align (e : Fin 3 → ℝ) (he : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1) :
    ∃ (a0 a1 b0 b1 : ℝ) (hu : a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 = 1),
      ∀ (v : Gauss4Space) (s : Bool), normSq4 v ≠ 0 →
        dot3 e (blochDir (su2Equiv a0 a1 b0 b1 hu v, s)) =
          (normSq2 v.1 - normSq2 v.2) / normSq4 v := by
  by_cases he2 : e 2 = -1
  · have he0 : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    have he1 : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    refine ⟨0, 0, 1, 0, by norm_num, ?_⟩
    intro v s hne
    have hns : normSq4 (su2Equiv 0 0 1 0 (by norm_num) v) = normSq4 v :=
      su2Equiv_normSq4 0 0 1 0 (by norm_num) v
    have hval : su2Equiv 0 0 1 0 (by norm_num) v = su2Linear 0 0 1 0 v := rfl
    unfold dot3 blochDir
    rw [hns, if_neg hne, hval, Fin.sum_univ_three, he0, he1, he2]
    simp only [su2Linear, LinearMap.coe_mk, AddHom.coe_mk, normSq2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_fin_one]
    ring
  · have hpos : 0 < 1 + e 2 := by
      have : -1 ≤ e 2 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
      exact lt_of_le_of_ne (by linarith) (fun h => he2 (by linarith))
    let c : ℝ := Real.sqrt ((1 + e 2) / 2)
    have hcpos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hcsq : c ^ 2 = (1 + e 2) / 2 := Real.sq_sqrt (by linarith)
    have hu : c ^ 2 + 0 ^ 2 + (-e 0 / (2 * c)) ^ 2 + (e 1 / (2 * c)) ^ 2 = 1 := by
      field_simp [hcpos.ne']
      nlinarith [hcsq, he]
    refine ⟨c, 0, -e 0 / (2 * c), e 1 / (2 * c), hu, ?_⟩
    intro v s hne
    have hns : normSq4 (su2Equiv c 0 (-e 0 / (2 * c)) (e 1 / (2 * c)) hu v) = normSq4 v :=
      su2Equiv_normSq4 c 0 (-e 0 / (2 * c)) (e 1 / (2 * c)) hu v
    have hval : su2Equiv c 0 (-e 0 / (2 * c)) (e 1 / (2 * c)) hu v =
        su2Linear c 0 (-e 0 / (2 * c)) (e 1 / (2 * c)) v := rfl
    unfold dot3 blochDir
    rw [hns, if_neg hne, hval, Fin.sum_univ_three]
    simp only [su2Linear, LinearMap.coe_mk, AddHom.coe_mk, normSq2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    set p : ℝ := 2 * c ^ 2
    have hp : p = 1 + e 2 := by dsimp [p]; linarith [hcsq]
    have h2c : (2 * c) ^ 2 = 2 * p := by dsimp [p]; ring
    have he0sq : e 0 ^ 2 = 1 - e 1 ^ 2 - e 2 ^ 2 := by linarith [he]
    have hcne : 2 * c ≠ 0 := by linarith
    -- Factor out common denominator (2*c)^2 * normSq4 v
    have hnum :
        e 0 * (2 * ((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) *
            (e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1) +
          (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) *
            (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2))) +
        e 1 * (2 * ((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) *
            (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2) -
          (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) *
            (e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1))) +
        e 2 * (((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) ^ 2 +
            (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) ^ 2) -
          ((e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1) ^ 2 +
            (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2) ^ 2)) =
        (2 * p) * (v.1.1 ^ 2 + v.1.2 ^ 2 - (v.2.1 ^ 2 + v.2.2 ^ 2)) := by
      have hfactor :
          e 0 * (2 * ((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) *
              (e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1) +
            (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) *
              (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2))) +
          e 1 * (2 * ((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) *
              (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2) -
            (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) *
              (e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1))) +
          e 2 * (((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) ^ 2 +
              (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) ^ 2) -
            ((e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1) ^ 2 +
              (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2) ^ 2)) =
          (v.1.1 ^ 2 + v.1.2 ^ 2 - (v.2.1 ^ 2 + v.2.2 ^ 2)) *
            ((2 * p - e 2) * (e 0 ^ 2 + e 1 ^ 2) + e 2 * p ^ 2) +
          2 * (v.1.1 * v.2.1 + v.1.2 * v.2.2) * e 0 * (p ^ 2 - (e 0 ^ 2 + e 1 ^ 2) - 2 * p * e 2) +
          2 * (v.1.1 * v.2.2 - v.1.2 * v.2.1) * e 1 * (p ^ 2 - (e 0 ^ 2 + e 1 ^ 2) - 2 * p * e 2) := by
        ring
      rw [hfactor, show e 0 ^ 2 + e 1 ^ 2 = 1 - e 2 ^ 2 by linarith [he], hp]
      ring
    have hmul :
        (e 0 * (2 * ((c * v.1.1 - 0 * v.1.2 + -e 0 / (2 * c) * v.2.1 - e 1 / (2 * c) * v.2.2) *
              (-(-e 0 / (2 * c)) * v.1.1 - e 1 / (2 * c) * v.1.2 + c * v.2.1 + 0 * v.2.2) +
            (c * v.1.2 + 0 * v.1.1 + -e 0 / (2 * c) * v.2.2 + e 1 / (2 * c) * v.2.1) *
              (-(-e 0 / (2 * c)) * v.1.2 + e 1 / (2 * c) * v.1.1 + c * v.2.2 - 0 * v.2.1)) / normSq4 v) +
        e 1 * (2 * ((c * v.1.1 - 0 * v.1.2 + -e 0 / (2 * c) * v.2.1 - e 1 / (2 * c) * v.2.2) *
              (-(-e 0 / (2 * c)) * v.1.2 + e 1 / (2 * c) * v.1.1 + c * v.2.2 - 0 * v.2.1) -
            (c * v.1.2 + 0 * v.1.1 + -e 0 / (2 * c) * v.2.2 + e 1 / (2 * c) * v.2.1) *
              (-(-e 0 / (2 * c)) * v.1.1 - e 1 / (2 * c) * v.1.2 + c * v.2.1 + 0 * v.2.2)) / normSq4 v) +
        e 2 * (((c * v.1.1 - 0 * v.1.2 + -e 0 / (2 * c) * v.2.1 - e 1 / (2 * c) * v.2.2) ^ 2 +
            (c * v.1.2 + 0 * v.1.1 + -e 0 / (2 * c) * v.2.2 + e 1 / (2 * c) * v.2.1) ^ 2 -
          ((-(-e 0 / (2 * c)) * v.1.1 - e 1 / (2 * c) * v.1.2 + c * v.2.1 + 0 * v.2.2) ^ 2 +
            (-(-e 0 / (2 * c)) * v.1.2 + e 1 / (2 * c) * v.1.1 + c * v.2.2 - 0 * v.2.1) ^ 2)) / normSq4 v)) *
        ((2 * c) ^ 2 * normSq4 v) =
        ((v.1.1 ^ 2 + v.1.2 ^ 2 - (v.2.1 ^ 2 + v.2.2 ^ 2)) / normSq4 v) *
        ((2 * c) ^ 2 * normSq4 v) := by
      have hL :
          (e 0 * (2 * ((c * v.1.1 - 0 * v.1.2 + -e 0 / (2 * c) * v.2.1 - e 1 / (2 * c) * v.2.2) *
                (-(-e 0 / (2 * c)) * v.1.1 - e 1 / (2 * c) * v.1.2 + c * v.2.1 + 0 * v.2.2) +
              (c * v.1.2 + 0 * v.1.1 + -e 0 / (2 * c) * v.2.2 + e 1 / (2 * c) * v.2.1) *
                (-(-e 0 / (2 * c)) * v.1.2 + e 1 / (2 * c) * v.1.1 + c * v.2.2 - 0 * v.2.1)) / normSq4 v) +
          e 1 * (2 * ((c * v.1.1 - 0 * v.1.2 + -e 0 / (2 * c) * v.2.1 - e 1 / (2 * c) * v.2.2) *
                (-(-e 0 / (2 * c)) * v.1.2 + e 1 / (2 * c) * v.1.1 + c * v.2.2 - 0 * v.2.1) -
              (c * v.1.2 + 0 * v.1.1 + -e 0 / (2 * c) * v.2.2 + e 1 / (2 * c) * v.2.1) *
                (-(-e 0 / (2 * c)) * v.1.1 - e 1 / (2 * c) * v.1.2 + c * v.2.1 + 0 * v.2.2)) / normSq4 v) +
          e 2 * (((c * v.1.1 - 0 * v.1.2 + -e 0 / (2 * c) * v.2.1 - e 1 / (2 * c) * v.2.2) ^ 2 +
              (c * v.1.2 + 0 * v.1.1 + -e 0 / (2 * c) * v.2.2 + e 1 / (2 * c) * v.2.1) ^ 2 -
            ((-(-e 0 / (2 * c)) * v.1.1 - e 1 / (2 * c) * v.1.2 + c * v.2.1 + 0 * v.2.2) ^ 2 +
              (-(-e 0 / (2 * c)) * v.1.2 + e 1 / (2 * c) * v.1.1 + c * v.2.2 - 0 * v.2.1) ^ 2)) / normSq4 v)) *
          ((2 * c) ^ 2 * normSq4 v) =
          e 0 * (2 * ((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) *
              (e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1) +
            (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) *
              (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2))) +
          e 1 * (2 * ((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) *
              (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2) -
            (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) *
              (e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1))) +
          e 2 * (((p * v.1.1 - e 0 * v.2.1 - e 1 * v.2.2) ^ 2 +
              (p * v.1.2 - e 0 * v.2.2 + e 1 * v.2.1) ^ 2) -
            ((e 0 * v.1.1 - e 1 * v.1.2 + p * v.2.1) ^ 2 +
              (e 0 * v.1.2 + e 1 * v.1.1 + p * v.2.2) ^ 2)) := by
        dsimp [p]; field_simp [hcne, hne]; ring
      rw [hL, hnum, h2c]
      field_simp [hne]; ring
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hcne) hne) hmul

theorem blochDir_uniformProjection : UniformProjection axisMeasure blochDir := by
  intro b hr l u hlu
  let e : Fin 3 → ℝ := fun k => b k / radius b
  have he : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have hrad : radius b ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 := by
      unfold radius; rw [Fin.sum_univ_three]; exact Real.sq_sqrt (by positivity)
    dsimp [e]; field_simp [hr.ne']; linarith
  obtain ⟨a0, a1, b0, b1, hu, halign⟩ := exists_su2_align e he
  let R := su2Equiv a0 a1 b0 b1 hu
  let f : AxisSpace → AxisSpace := Prod.map R id
  have hmp : MeasurePreserving f axisMeasure axisMeasure :=
    (su2Equiv_measurePreserving a0 a1 b0 b1 hu).prod (MeasurePreserving.id fairBool)
  let E : Set AxisSpace := {v | l < dot3 b (blochDir v) ∧ dot3 b (blochDir v) < u}
  have hEmeas : MeasurableSet E := by
    have hm : Measurable (fun v => dot3 b (blochDir v)) := dot_meas blochDir_measurable b
    exact (hm measurableSet_Ioi).inter (hm measurableSet_Iio)
  change axisMeasure.real E = max 0 (min u (radius b) - max l (-radius b)) / (2 * radius b)
  have hpre : axisMeasure.real E = axisMeasure.real (f ⁻¹' E) := by
    unfold Measure.real
    rw [hmp.measure_preimage hEmeas.nullMeasurableSet]
  rw [hpre]
  let S0 : Set Gauss4Space := {x | normSq4 x ≠ 0 ∧
    l / radius b < (normSq2 x.1 - normSq2 x.2) / normSq4 x ∧
    (normSq2 x.1 - normSq2 x.2) / normSq4 x < u / radius b}
  let Z0 : Set Gauss4Space := {x | normSq4 x = 0}
  have hZ0 : gauss4 Z0 = 0 := by
    refine measure_mono_null ?_ gauss4_axis_zero_eq_zero
    intro x hx; left
    change normSq4 x = 0 at hx
    have h1 : 0 ≤ normSq2 x.1 := by unfold normSq2; positivity
    have h2 : 0 ≤ normSq2 x.2 := by unfold normSq2; positivity
    unfold normSq4 at hx; linarith
  have hZ0prod : axisMeasure (Z0 ×ˢ Set.univ) = 0 := by
    simp [axisMeasure, Measure.prod_prod, hZ0]
  have hmeq : axisMeasure.real (f ⁻¹' E) = gauss4.real S0 := by
    have hS : axisMeasure.real (S0 ×ˢ Set.univ) = gauss4.real S0 := by
      rw [Measure.real, Measure.real, axisMeasure, Measure.prod_prod, measure_univ, mul_one]
    rw [← hS]
    unfold Measure.real; congr 1; apply measure_congr
    filter_upwards [compl_mem_ae_iff.mpr hZ0prod] with ⟨x, s⟩ hv
    have hx : normSq4 x ≠ 0 := fun h => hv ⟨h, trivial⟩
    have hdot : dot3 b (blochDir (f (x, s))) = radius b * dot3 e (blochDir (R x, s)) := by
      change dot3 b (blochDir (R x, s)) = radius b * dot3 e (blochDir (R x, s))
      unfold dot3; rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [e]; field_simp [hr.ne']
    apply propext
    change (l < dot3 b (blochDir (f (x, s))) ∧ dot3 b (blochDir (f (x, s))) < u) ↔
      ((normSq4 x ≠ 0 ∧ l / radius b < (normSq2 x.1 - normSq2 x.2) / normSq4 x ∧
        (normSq2 x.1 - normSq2 x.2) / normSq4 x < u / radius b) ∧ s ∈ Set.univ)
    rw [hdot, halign x s hx]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨hx, (div_lt_iff₀ hr).mpr (by linarith), (lt_div_iff₀ hr).mpr (by linarith)⟩, trivial⟩
    · rintro ⟨⟨_, h1, h2⟩, _⟩
      exact ⟨by linarith [(div_lt_iff₀ hr).mp h1], by linarith [(lt_div_iff₀ hr).mp h2]⟩
  rw [hmeq, z_coord_interval_eq (l / radius b) (u / radius b) (div_le_div_of_nonneg_right hlu hr.le)]
  have hmin : min (u / radius b) 1 = min u (radius b) / radius b := by
    rw [← div_self hr.ne', min_div_div_right hr.le]
  have hmax : max (l / radius b) (-1) = max l (-radius b) / radius b := by
    rw [show (-1 : ℝ) = -radius b / radius b by field_simp [hr.ne'], max_div_div_right hr.le]
  rw [hmin, hmax, ← sub_div, show (0 : ℝ) = 0 / radius b by simp, max_div_div_right hr.le]
  ring_nf

def sphereAxisLaw : AxisLaw axisMeasure where
  dir := blochDir
  flip := blochFlip
  symmetric := blochFlip_measurePreserving
  antipodal := blochFlip_antipodal
  support := blochDir_support
  cap := cap_of_projection blochDir_measurable blochDir_uniformProjection

end
end FinalLayer.Repaired
