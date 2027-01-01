import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Paper.Seeded.ChannelsConcrete
import FinalLayer.Rotations

/-!
# Concrete Spherical `AxisLaw` on `U(2)` Haar Measure (Archimedes' Hat-Box Theorem)

This module constructs the concrete `FinalLayer.AxisLaw haarU2` on `Gate Qubit` (`U(2)`),
proving every single field from scratch without any axioms or `sorry`:

1. `dirU2 W : Fin 3 → ℝ`, the Bloch axis of `W† Z W = ∑ k, dirU2 W k • σ_k`, proved
   continuous/measurable, unit-norm (`‖dirU2 W‖₂ = 1`), and antipodal under left
   multiplication by `pauliXGate` (`X Z X = -Z`).
2. `realMat` isomorphism `U(2) ↪ O(4)` preserving Lebesgue measure on `ℝ⁴` via
   `Measure.addHaar_preimage_linearMap` (`|det(realMat W)| = 1`).
3. Bidisk-to-unit-square pushforward: on the unit disk `D ⊂ ℝ²`, `v ↦ ‖v‖²` pushes
   normalized area measure to `Unif[0, 1]` by `Measure.addHaar_smul`, so on `D × D ⊂ ℝ⁴`
   the pair `(‖z₀‖², ‖z₁‖²)` is `Unif([0, 1]²)`. Conditioning on the unit 4-ball
   `{x + y ≤ 1}` (area `1/2`) immediately gives `λ₄(B⁴ ∩ {x < c(x + y)}) / λ₄(B⁴) = c`
   for every `c ∈ [0, 1]`.
4. Fubini invariance between `haarU2` and normalized `B⁴` proves `2 |W₀₀|² - 1 ~ Unif[-1, 1]`.
5. Spectral diagonalization of `b · σ` + right-invariance of `haarU2` gives
   `uniformProjection_dirU2 : UniformProjection haarU2 dirU2` and hence
   `concreteAxisLaw : AxisLaw haarU2`.
-/

set_option autoImplicit false
namespace Paper.Seeded.SphereAxis
open Finset Matrix MeasureTheory Real FinalLayer Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete
open scoped ComplexConjugate Pointwise
noncomputable section

/-! ## 1. Bloch Direction `dirU2 : Gate Qubit → Fin 3 → ℝ` -/

/-- The Bloch unit vector `d(W) ∈ S²` representing `W† Z W = ∑ k, d_k(W) σ_k`. -/
def dirU2 (W : Gate Qubit) : Fin 3 → ℝ :=
  fun k => (1 / 2 : ℝ) * (sigma k * (star W.val * sigma 2 * W.val)).trace.re

private lemma hermitian_traceless_pauli_expand (M : Mat Qubit)
    (hM_herm : M.IsHermitian) (hM_tr : M.trace = 0) :
    M = ∑ k : Fin 3, ((((1 / 2 : ℝ) * (sigma k * M).trace.re : ℝ)) : ℂ) • sigma k := by
  have h00 : (M 0 0).im = 0 := by
    have := congrFun (congrFun hM_herm 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at this
    linarith
  have h11 : (M 1 1).im = 0 := by
    have := congrFun (congrFun hM_herm 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at this
    linarith
  have h10 : M 1 0 = star (M 0 1) := by
    have := congrFun (congrFun hM_herm 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have htr_re : (M 0 0).re + (M 1 1).re = 0 := by
    have := congrArg Complex.re hM_tr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_three,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sigma, pauli,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    apply Complex.ext <;> simp [h00, h11, h10, Complex.star_def] <;> linarith)

/-- `W† Z W` equals `∑ k, dirU2 W k • σ_k`. -/
theorem conj_Z_eq_dirU2 (W : Gate Qubit) :
    star W.val * sigma 2 * W.val = ∑ k : Fin 3, ((dirU2 W k : ℝ) : ℂ) • sigma k := by
  have hZ : star (sigma 2) = sigma 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigma, pauli]
  have hM_herm : (star W.val * sigma 2 * W.val).IsHermitian := by
    change star (star W.val * sigma 2 * W.val) = star W.val * sigma 2 * W.val
    rw [Matrix.star_mul, Matrix.star_mul, star_star, hZ, mul_assoc]
  have hM_tr : (star W.val * sigma 2 * W.val).trace = 0 := by
    rw [Matrix.trace_mul_cycle, W.prop.2, one_mul]
    simp [sigma, pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  exact hermitian_traceless_pauli_expand (star W.val * sigma 2 * W.val) hM_herm hM_tr

/-- Exact Heisenberg projector identity for `W† |s⟩⟨s| W`:
`W† |0⟩⟨0| W = (I + dirU2 W · σ)/2` and `W† |1⟩⟨1| W = (I - dirU2 W · σ)/2`. -/
theorem conj_proj_eq_dirU2 (W : Gate Qubit) (b : Bool) :
    star W.val * (if b then proj1 else proj0) * W.val =
    ((1 / 2 : ℝ) : ℂ) • ((1 : Mat Qubit) +
      ((if b then (-1 : ℝ) else 1 : ℝ) : ℂ) • ∑ k : Fin 3, ((dirU2 W k : ℝ) : ℂ) • sigma k) := by
  have hp : (if b then proj1 else proj0) =
      ((1 / 2 : ℝ) : ℂ) • ((1 : Mat Qubit) + ((if b then (-1 : ℝ) else 1 : ℝ) : ℂ) • sigma 2) := by
    cases b <;> (ext i j; fin_cases i <;> fin_cases j <;> (simp [proj0, proj1, sigma, pauli]; try norm_num))
  rw [hp, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, W.prop.1,
      Matrix.mul_smul, Matrix.smul_mul, conj_Z_eq_dirU2 W]

theorem continuous_dirU2 : Continuous dirU2 := by
  refine continuous_pi fun k => Continuous.mul continuous_const ?_
  refine Complex.continuous_re.comp ?_
  unfold Matrix.trace Matrix.diag
  refine continuous_finset_sum univ fun i _ => ?_
  have hmul : Continuous fun W : Gate Qubit => sigma k * (star W.val * sigma 2 * W.val) :=
    continuous_const.mul ((continuous_star.comp continuous_subtype_val).mul continuous_const |>.mul
      continuous_subtype_val)
  exact (continuous_apply i).comp ((continuous_apply i).comp hmul)

theorem measurable_dirU2 : Measurable dirU2 := continuous_dirU2.measurable

theorem dirU2_antipodal (W : Gate Qubit) : dirU2 (pauliXGate * W) = fun k => -dirU2 W k := by
  funext k
  unfold dirU2
  have hXZX : pauli 1 * sigma 2 * pauli 1 = -sigma 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigma, pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : star (pauliXGate * W).val * sigma 2 * (pauliXGate * W).val =
      -(star W.val * sigma 2 * W.val) := by
    calc star (pauliXGate * W).val * sigma 2 * (pauliXGate * W).val
        = star W.val * (pauli 1 * sigma 2 * pauli 1) * W.val := by
            simp only [Submonoid.coe_mul, Matrix.star_mul, pauliXGate, pauli_star, mul_assoc]
      _ = star W.val * (-sigma 2) * W.val := by rw [hXZX]
      _ = -(star W.val * sigma 2 * W.val) := by simp [Matrix.mul_neg, Matrix.neg_mul]
  rw [hconj, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  ring

theorem dirU2_normSq (W : Gate Qubit) : ∑ k : Fin 3, (dirU2 W k) ^ 2 = 1 := by
  let M : Mat Qubit := star W.val * sigma 2 * W.val
  have hM2 : M * M = 1 := by
    unfold M
    have hZ2 : sigma 2 * sigma 2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigma, pauli, Matrix.mul_apply, Fin.sum_univ_two]
    calc star W.val * sigma 2 * W.val * (star W.val * sigma 2 * W.val)
        = star W.val * sigma 2 * (W.val * star W.val) * sigma 2 * W.val := by simp only [mul_assoc]
      _ = star W.val * (sigma 2 * sigma 2) * W.val := by rw [W.prop.2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hZ2, mul_one, W.prop.1]
  have htr : (M * M).trace.re = 2 := by
    rw [hM2]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htr2 : (M * M).trace.re = 2 * ∑ k : Fin 3, (dirU2 W k) ^ 2 := by
    have hMeq : M = ∑ k : Fin 3, ((dirU2 W k : ℝ) : ℂ) • sigma k := conj_Z_eq_dirU2 W
    rw [hMeq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      sigma, pauli]
    ring
  linarith

theorem dirU2_support (b : Fin 3 → ℝ) (W : Gate Qubit) : |dot3 b (dirU2 W)| ≤ radius b := by
  have hcs : (dot3 b (dirU2 W)) ^ 2 ≤ (∑ k : Fin 3, b k ^ 2) * (∑ k : Fin 3, (dirU2 W k) ^ 2) := by
    unfold dot3
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (b 0 * dirU2 W 1 - b 1 * dirU2 W 0),
               sq_nonneg (b 0 * dirU2 W 2 - b 2 * dirU2 W 0),
               sq_nonneg (b 1 * dirU2 W 2 - b 2 * dirU2 W 1)]
  rw [dirU2_normSq W, mul_one] at hcs
  have hsq : |dot3 b (dirU2 W)| ^ 2 ≤ (radius b) ^ 2 := by
    rw [sq_abs, radius, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
    exact hcs
  have hr : 0 ≤ radius b := Real.sqrt_nonneg _
  nlinarith [abs_nonneg (dot3 b (dirU2 W)), sq_nonneg (|dot3 b (dirU2 W)| - radius b)]

/-- Third component `dirU2 W 2 = 2 ‖W 0 0‖² - 1`. -/
theorem dirU2_z (W : Gate Qubit) : dirU2 W 2 = 2 * ‖W.val 0 0‖ ^ 2 - 1 := by
  have hrow : ‖W.val 0 0‖ ^ 2 + ‖W.val 0 1‖ ^ 2 = 1 := by
    have h := congrFun (congrFun W.prop.2 0) 0
    have hre := congrArg Complex.re h
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Fin.sum_univ_two, Complex.add_re] at hre
    have h0 : (W.val 0 0 * star (W.val 0 0)).re = ‖W.val 0 0‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : (W.val 0 1 * star (W.val 0 1)).re = ‖W.val 0 1‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hcol : ‖W.val 0 0‖ ^ 2 + ‖W.val 1 0‖ ^ 2 = 1 := by
    have h := congrFun (congrFun W.prop.1 0) 0
    have hre := congrArg Complex.re h
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Fin.sum_univ_two, Complex.add_re] at hre
    have h0 : (star (W.val 0 0) * W.val 0 0).re = ‖W.val 0 0‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : (star (W.val 1 0) * W.val 1 0).re = ‖W.val 1 0‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hrow1 : ‖W.val 1 0‖ ^ 2 + ‖W.val 1 1‖ ^ 2 = 1 := by
    have h := congrFun (congrFun W.prop.2 1) 1
    have hre := congrArg Complex.re h
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Fin.sum_univ_two, Complex.add_re] at hre
    have h0 : (W.val 1 0 * star (W.val 1 0)).re = ‖W.val 1 0‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : (W.val 1 1 * star (W.val 1 1)).re = ‖W.val 1 1‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  unfold dirU2
  have hexp : (sigma 2 * (star W.val * sigma 2 * W.val)).trace.re =
      ‖W.val 0 0‖ ^ 2 - ‖W.val 1 0‖ ^ 2 - ‖W.val 0 1‖ ^ 2 + ‖W.val 1 1‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two, sigma, pauli, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Complex.star_def, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [hexp]
  linarith

/-! ## 2. Real `4 × 4` Representation `U(2) ↪ O(4)` and Lebesgue Preservation -/

/-- Real `4 × 4` matrix corresponding to multiplication of `(z₀, z₁) ∈ ℂ²` by `A ∈ M₂(ℂ)`
in real coordinates `(Re z₀, Im z₀, Re z₁, Im z₁)`. -/
def realMat (A : Mat Qubit) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(A 0 0).re, -(A 0 0).im, (A 0 1).re, -(A 0 1).im],
      ![(A 0 0).im,  (A 0 0).re, (A 0 1).im,  (A 0 1).re],
      ![(A 1 0).re, -(A 1 0).im, (A 1 1).re, -(A 1 1).im],
      ![(A 1 0).im,  (A 1 0).re, (A 1 1).im,  (A 1 1).re]]

theorem realMat_one : realMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realMat]

theorem realMat_mul (A B : Mat Qubit) : realMat (A * B) = realMat A * realMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [realMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    ring)

theorem realMat_star (A : Mat Qubit) : realMat (star A) = (realMat A)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realMat, Matrix.star_apply, Complex.star_def]

theorem realMat_unitary_det (W : Gate Qubit) : |(realMat W.val).det| = 1 := by
  have horth : (realMat W.val)ᵀ * realMat W.val = 1 := by
    rw [← realMat_star, ← realMat_mul, W.prop.1, realMat_one]
  have hdet : (realMat W.val).det ^ 2 = 1 := by
    have h := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq (realMat W.val).det]
  have habs : |(realMat W.val).det| ^ 2 = 1 := by rw [sq_abs]; exact hdet
  nlinarith [abs_nonneg (realMat W.val).det, sq_nonneg (|(realMat W.val).det| - 1)]

/-- Pair `(v₀, v₁) ∈ ℝ² × ℝ²` encoded as a vector in `Fin 4 → ℝ`. -/
def pairToR4Fun (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 4 → ℝ :=
  ![p.1 0, p.1 1, p.2 0, p.2 1]

def r4ToPairFun (v : Fin 4 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![v 0, v 1], ![v 2, v 3])

theorem continuous_pairToR4Fun : Continuous pairToR4Fun := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [pairToR4Fun] using (continuous_apply 0).comp continuous_fst
  · simpa [pairToR4Fun] using (continuous_apply 1).comp continuous_fst
  · simpa [pairToR4Fun] using (continuous_apply 0).comp continuous_snd
  · simpa [pairToR4Fun] using (continuous_apply 1).comp continuous_snd

theorem continuous_r4ToPairFun : Continuous r4ToPairFun := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  · fin_cases i
    · exact continuous_apply 2
    · exact continuous_apply 3

def pairToR4 : (Fin 2 → ℝ) × (Fin 2 → ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  { toFun := pairToR4Fun
    invFun := r4ToPairFun
    left_inv := fun ⟨x, y⟩ => by
      apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
    right_inv := fun v => by
      funext i; fin_cases i <;> rfl
    measurable_toFun := continuous_pairToR4Fun.measurable
    measurable_invFun := continuous_r4ToPairFun.measurable }

/-- Action of `W ∈ U(2)` on `ℝ² × ℝ² ≅ ℂ²`. -/
def actR4 (W : Gate Qubit) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  pairToR4.symm (realMat W.val *ᵥ pairToR4 p)

theorem pairToR4_measurePreserving :
    MeasurePreserving pairToR4 (volume.prod volume) (volume : Measure (Fin 4 → ℝ)) := by
  refine ⟨pairToR4.measurable, ?_⟩
  conv_rhs => rw [volume_pi]
  refine (Measure.pi_eq (μ := fun _ : Fin 4 => (volume : Measure ℝ)) fun s hs => ?_).symm
  rw [Measure.map_apply pairToR4.measurable (MeasurableSet.univ_pi hs)]
  have hpre : pairToR4 ⁻¹' Set.univ.pi s =
      (Set.univ.pi ![s 0, s 1]) ×ˢ (Set.univ.pi ![s 2, s 3]) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · exact h 0
        · exact h 1
      · fin_cases i
        · exact h 2
        · exact h 3
    · rintro ⟨hu, hv⟩ i
      fin_cases i
      · exact hu 0
      · exact hu 1
      · exact hv 0
      · exact hv 1
  rw [hpre, Measure.prod_prod, volume_pi, Measure.pi_pi, Measure.pi_pi]
  simp only [Fin.prod_univ_four, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, mul_assoc]

/-- Squared norm on `ℝ²`. -/
def sqNorm2 (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

theorem continuous_sqNorm2 : Continuous sqNorm2 :=
  ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)

theorem measurable_sqNorm2 : Measurable sqNorm2 := continuous_sqNorm2.measurable

theorem sqNorm2_nonneg (v : Fin 2 → ℝ) : 0 ≤ sqNorm2 v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem actR4_preserves_norm (W : Gate Qubit) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    sqNorm2 (actR4 W p).1 + sqNorm2 (actR4 W p).2 = sqNorm2 p.1 + sqNorm2 p.2 := by
  let v := pairToR4 p
  let w := realMat W.val *ᵥ v
  have hlhs : sqNorm2 (actR4 W p).1 + sqNorm2 (actR4 W p).2 = dotProduct w w := by
    simp [actR4, sqNorm2, pairToR4, r4ToPairFun, dotProduct, Fin.sum_univ_four, w, v, sq]; ring
  have hrhs : sqNorm2 p.1 + sqNorm2 p.2 = dotProduct v v := by
    simp [sqNorm2, pairToR4, pairToR4Fun, dotProduct, Fin.sum_univ_four, v, sq]; ring
  rw [hlhs, hrhs]
  have horth : (realMat W.val)ᵀ * realMat W.val = 1 := by
    rw [← realMat_star, ← realMat_mul, W.prop.1, realMat_one]
  have hadj : dotProduct (realMat W.val *ᵥ v) (realMat W.val *ᵥ v) =
      dotProduct v ((realMat W.val)ᵀ *ᵥ (realMat W.val *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    ring
  calc dotProduct (realMat W.val *ᵥ v) (realMat W.val *ᵥ v)
      = dotProduct v ((realMat W.val)ᵀ *ᵥ (realMat W.val *ᵥ v)) := hadj
    _ = dotProduct v (((realMat W.val)ᵀ * realMat W.val) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v v := by rw [horth, Matrix.one_mulVec]

theorem actR4_measurePreserving (W : Gate Qubit) :
    MeasurePreserving (actR4 W) (volume.prod volume) (volume.prod volume) := by
  have hlin : MeasurePreserving (fun v : Fin 4 → ℝ => realMat W.val *ᵥ v) volume volume := by
    let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Matrix.toLin' (realMat W.val)
    have hdet_abs : |LinearMap.det f| = 1 := by
      simpa [f, LinearMap.det_toLin'] using realMat_unitary_det W
    have hdet_ne : LinearMap.det f ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hdet_abs; norm_num at hdet_abs
    have hmeas : Measurable (fun v : Fin 4 → ℝ => realMat W.val *ᵥ v) :=
      (f.continuous_of_finiteDimensional).measurable
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs]
    have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 4 → ℝ)) hdet_ne s
    have hinv : |(LinearMap.det f)⁻¹| = 1 := by rw [abs_inv, hdet_abs, inv_one]
    change volume (f ⁻¹' s) = volume s
    rw [hpre, hinv, ENNReal.ofReal_one, one_mul]
  exact ((MeasurePreserving.symm pairToR4 pairToR4_measurePreserving).comp hlin).comp
    pairToR4_measurePreserving

/-! ## 3. Unit Disk & Bidisk Pushforward to `Unif([0, 1]²)` -/

/-- Closed unit disk `D = {v ∈ ℝ² | v₀² + v₁² ≤ 1}`. -/
def unitDisk : Set (Fin 2 → ℝ) := {v | sqNorm2 v ≤ 1}

theorem measurableSet_unitDisk : MeasurableSet unitDisk :=
  isClosed_le continuous_sqNorm2 continuous_const |>.measurableSet

theorem volume_unitDisk_pos : 0 < (volume : Measure (Fin 2 → ℝ)) unitDisk := by
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) (1 / 2)
  have hsub : box ⊆ unitDisk := by
    intro v hv
    have h0 := hv 0 (Set.mem_univ _)
    have h1 := hv 1 (Set.mem_univ _)
    change v 0 ^ 2 + v 1 ^ 2 ≤ 1
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hpos : 0 < (volume : Measure (Fin 2 → ℝ)) box := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_pos (by norm_num) (by norm_num)
  exact lt_of_lt_of_le hpos (measure_mono hsub)

theorem volume_unitDisk_lt_top : (volume : Measure (Fin 2 → ℝ)) unitDisk < ⊤ := by
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hsub : unitDisk ⊆ box := by
    intro v hv i _
    have hle : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := hv
    fin_cases i
    · change -1 ≤ v 0 ∧ v 0 ≤ 1; constructor <;> nlinarith [sq_nonneg (v 1)]
    · change -1 ≤ v 1 ∧ v 1 ≤ 1; constructor <;> nlinarith [sq_nonneg (v 0)]
  have hfin : (volume : Measure (Fin 2 → ℝ)) box < ⊤ := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Icc]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  exact lt_of_le_of_lt (measure_mono hsub) hfin

/-- Normalized uniform probability measure on the unit disk `D ⊂ ℝ²`. -/
def diskProb : Measure (Fin 2 → ℝ) :=
  ((volume : Measure (Fin 2 → ℝ)) unitDisk)⁻¹ • (volume : Measure (Fin 2 → ℝ)).restrict unitDisk

instance : IsProbabilityMeasure diskProb := by
  constructor
  unfold diskProb
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel volume_unitDisk_pos.ne' volume_unitDisk_lt_top.ne

/-- Key scaling theorem: under `diskProb`, `v ↦ ‖v‖²` is EXACTLY `Unif[0, 1]`! -/
theorem diskProb_map_sqNorm2 :
    diskProb.map sqNorm2 = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  haveI : IsFiniteMeasure (diskProb.map sqNorm2) := Measure.isFiniteMeasure_map diskProb sqNorm2
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply measurable_sqNorm2 measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  unfold diskProb
  rw [Measure.smul_apply, Measure.restrict_apply (measurable_sqNorm2 measurableSet_Iic), smul_eq_mul]
  by_cases ht0 : t < 0
  · have hemp : sqNorm2 ⁻¹' Set.Iic t ∩ unitDisk = ∅ := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hle _
      linarith [sqNorm2_nonneg v]
    have hemp2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2 _; linarith
    rw [hemp, hemp2, measure_empty, measure_empty, mul_zero]
  · push_neg at ht0
    by_cases ht1 : t ≤ 1
    · have hset : sqNorm2 ⁻¹' Set.Iic t ∩ unitDisk = (Real.sqrt t) • unitDisk := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, unitDisk, Set.mem_setOf_eq,
          Set.mem_smul_set]
        constructor
        · intro ⟨hvt, _⟩
          by_cases ht_eq : t = 0
          · subst ht_eq
            change v 0 ^ 2 + v 1 ^ 2 ≤ 0 at hvt
            have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
            have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
            refine ⟨0, by simp [sqNorm2], ?_⟩
            funext i; fin_cases i <;> simp [hv0, hv1]
          · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
            have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
            refine ⟨(Real.sqrt t)⁻¹ • v, ?_, by simp [smul_smul, mul_inv_cancel₀ hs_pos.ne']⟩
            unfold sqNorm2 at hvt ⊢
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht0]
            rw [← mul_add, inv_mul_le_iff₀ ht_pos, mul_one]
            exact hvt
        · rintro ⟨w, hw, rfl⟩
          have hsq : sqNorm2 ((Real.sqrt t) • w) = t * sqNorm2 w := by
            unfold sqNorm2; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ht0]; ring
          rw [hsq]
          exact ⟨by nlinarith, by nlinarith [sqNorm2_nonneg w]⟩
      rw [hset, Measure.addHaar_smul]
      have hfinrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
      rw [hfinrank, Real.sq_sqrt ht0, abs_of_nonneg ht0, mul_left_comm,
          ENNReal.inv_mul_cancel volume_unitDisk_pos.ne' volume_unitDisk_lt_top.ne, mul_one]
      have hIcc : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
        · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · intro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht1⟩
      rw [hIcc, Real.volume_Icc, sub_zero]
    · push_neg at ht1
      have hset : sqNorm2 ⁻¹' Set.Iic t ∩ unitDisk = unitDisk := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, unitDisk,
          Set.mem_setOf_eq, and_iff_right_iff_imp]; intro h; linarith
      have hIcc : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
        intro ⟨_, h2⟩; linarith
      rw [hset, hIcc, ENNReal.inv_mul_cancel volume_unitDisk_pos.ne' volume_unitDisk_lt_top.ne,
          Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-! ## 4. Exact 4-Ball Ratio Calculation on `[0, 1]²` -/

/-- Closed unit 4-ball in `ℝ² × ℝ²`. -/
def unitBall4 : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p | sqNorm2 p.1 + sqNorm2 p.2 ≤ 1}

theorem measurableSet_unitBall4 : MeasurableSet unitBall4 :=
  isClosed_le ((continuous_sqNorm2.comp continuous_fst).add (continuous_sqNorm2.comp continuous_snd))
    continuous_const |>.measurableSet

/-- Explicit helper for finite scalar `c ≠ ⊤`: `((c • μ).prod (c • ν)) s = (c * c) * (μ.prod ν) s`. -/
private lemma smul_prod_smul_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {c : ENNReal} (hc : c ≠ ⊤) (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    ((c • μ).prod (c • ν)) s = (c * c) * (μ.prod ν) s := by
  haveI : IsFiniteMeasure (c • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν Set.univ)⟩
  rw [Measure.prod_apply hs, Measure.prod_apply hs, lintegral_smul_measure]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [lintegral_const_mul' c _ hc, ← mul_assoc]

/-- Explicit area of the triangle `{(x, y) ∈ [0,1]² | 0 < x + y ≤ 1, x < c(x + y)}` is `c / 2`! -/
private lemma unifSq_triangle_lt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    (μI.prod μI) {p : ℝ × ℝ | 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.1 < c * (p.1 + p.2)} =
    ENNReal.ofReal (c / 2) := by
  intro μI
  haveI : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.1 < c * (p.1 + p.2)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
       (measurableSet_lt measurable_fst (measurable_const.mul (measurable_fst.add measurable_snd))))
  rw [Measure.prod_apply hS]
  by_cases hc_zero : c = 0
  · subst hc_zero
    have hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, μI (Prod.mk x ⁻¹' S) = 0 := by
      intro x hx
      have hemp : Prod.mk x ⁻¹' S ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, S, zero_mul,
          Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]; intro ⟨_, _, hlt⟩ _
        linarith [hx.1]
      rw [Measure.restrict_apply (hS.preimage measurable_prodMk_left), hemp, measure_empty]
    calc ∫⁻ x, μI (Prod.mk x ⁻¹' S) ∂μI
        = ∫⁻ _ : ℝ, (0 : ENNReal) ∂μI :=
            setLIntegral_congr_fun measurableSet_Icc (Filter.Eventually.of_forall hzero)
      _ = ENNReal.ofReal (0 / 2) := by simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
    have hslice : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        μI (Prod.mk x ⁻¹' S) = ENNReal.ofReal (max 0 (1 - x / c)) := by
      intro x hx
      rw [Measure.restrict_apply (hS.preimage measurable_prodMk_left)]
      by_cases hxc : x < c
      · have hset : Prod.mk x ⁻¹' S ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc ((1 - c) / c * x) (1 - x) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, S, Set.mem_Icc, Set.mem_Ioc]
          have h1c_nn : 0 ≤ (1 - c) / c * x :=
            mul_nonneg (div_nonneg (by linarith) hc_pos.le) hx.1.le
          constructor
          · intro ⟨⟨_, hle1, hlt⟩, _, _⟩
            refine ⟨?_, by linarith⟩
            rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos]
            linarith
          · intro ⟨hlo, hhi⟩
            refine ⟨⟨by linarith [hx.1], by linarith, ?_⟩, by linarith, by linarith [hx.1]⟩
            rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos] at hlo
            linarith
        rw [hset, Real.volume_Ioc]
        have hlen : 1 - x - (1 - c) / c * x = 1 - x / c := by field_simp [hc_pos.ne']; ring
        have hpos : 0 ≤ 1 - x / c := by
          rw [sub_nonneg, div_le_one hc_pos]; exact hxc.le
        rw [hlen, max_eq_right hpos]
      · push_neg at hxc
        have hemp : Prod.mk x ⁻¹' S ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, S, Set.mem_Icc,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro ⟨_, hle1, hlt⟩ _
          have : c * (x + y) ≤ c := mul_le_of_le_one_right hc0 hle1
          linarith
        rw [hemp, measure_empty]
        have hneg : 1 - x / c ≤ 0 := by
          rw [sub_nonpos, one_le_div hc_pos]; exact hxc
        rw [max_eq_left hneg, ENNReal.ofReal_zero]
    have hIoo_ae : ∀ᵐ x ∂μI, μI (Prod.mk x ⁻¹' S) = ENNReal.ofReal (max 0 (1 - x / c)) := by
      have hmem : ∀ᵐ x ∂μI, x ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff]
        change μI (Set.Ioo (0 : ℝ) 1)ᶜ = 0
        rw [Measure.restrict_apply measurableSet_Ioo.compl]
        have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
          intro x ⟨hnot, h0, h1⟩
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · by_cases hx1 : x = 1
            · exact Or.inr hx1
            · exact absurd ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hx1⟩ hnot
        exact measure_mono_null hsub (Set.Finite.measure_zero (Set.toFinite _) volume)
      exact hmem.mono fun x hx => hslice x hx
    rw [lintegral_congr_ae hIoo_ae]
    have hcont : Continuous (fun x : ℝ => max 0 (1 - x / c)) :=
      continuous_const.max (continuous_const.sub (continuous_id.div_const c))
    have hint : IntegrableOn (fun x : ℝ => max 0 (1 - x / c)) (Set.Icc (0 : ℝ) 1) volume :=
      hcont.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => le_max_left _ _)]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1)]
    have hpart1 : ∫ x in (0 : ℝ)..c, max 0 (1 - x / c) = c / 2 := by
      have heq : Set.EqOn (fun x => max 0 (1 - x / c)) (fun x => 1 - x / c) (Set.uIcc 0 c) := by
        intro x hx
        rw [Set.uIcc_of_le hc0] at hx
        exact max_eq_right (by rw [sub_nonneg, div_le_one hc_pos]; exact hx.2)
      rw [intervalIntegral.integral_congr heq]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) c,
          HasDerivAt (fun t => t - t ^ 2 / (2 * c)) (1 - x / c) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * c)) (2 * x / (2 * c)) x := by
          simpa using (hasDerivAt_pow 2 x).div_const (2 * c)
        convert h1.sub h2 using 1
        field_simp [hc_pos.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub (continuous_id.div_const c)).intervalIntegrable 0 c)]
      field_simp [hc_pos.ne']; ring
    have hpart2 : ∫ x in c..(1 : ℝ), max 0 (1 - x / c) = 0 := by
      have heq : Set.EqOn (fun x => max 0 (1 - x / c)) (fun _ => 0) (Set.uIcc c 1) := by
        intro x hx
        rw [Set.uIcc_of_le hc1] at hx
        exact max_eq_left (by rw [sub_nonpos, one_le_div hc_pos]; exact hx.1)
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    rw [hpart1, hpart2, add_zero]

private lemma unifSq_triangle_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    (μI.prod μI) {p : ℝ × ℝ | 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.1 ≤ c * (p.1 + p.2)} =
    ENNReal.ofReal (c / 2) := by
  intro μI
  haveI : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  let Slt : Set (ℝ × ℝ) := {p | 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.1 < c * (p.1 + p.2)}
  let Sle : Set (ℝ × ℝ) := {p | 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.1 ≤ c * (p.1 + p.2)}
  let Seq : Set (ℝ × ℝ) := {p | 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.1 = c * (p.1 + p.2)}
  have hSeq_zero : (μI.prod μI) Seq = 0 := by
    have hSeq_meas : MeasurableSet Seq :=
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
        ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
         (measurableSet_eq_fun measurable_fst (measurable_const.mul (measurable_fst.add measurable_snd))))
    by_cases hc_zero : c = 0
    · subst hc_zero
      have hsub : Seq ⊆ ({0} : Set ℝ) ×ˢ Set.univ := by
        intro p hp; exact ⟨by simpa using hp.2.2, trivial⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod]
      have hz : μI {0} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton 0)]
        exact measure_mono_null Set.inter_subset_left (by simp)
      rw [hz, zero_mul]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      rw [Measure.prod_apply hSeq_meas]
      have hslice : ∀ x : ℝ, μI (Prod.mk x ⁻¹' Seq) = 0 := by
        intro x
        have hsub : Prod.mk x ⁻¹' Seq ⊆ {((1 - c) / c) * x} := by
          intro y hy
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Seq] at hy
          simp only [Set.mem_singleton_iff]
          field_simp [hc_pos.ne']
          linarith [hy.2.2]
        refine measure_mono_null hsub ?_
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (by simp)
      simp_rw [hslice, lintegral_zero]
  have hunion : Sle = Slt ∪ Seq := by
    ext p; simp only [Sle, Slt, Seq, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro ⟨h1, h2, h3⟩; rcases lt_or_eq_of_le h3 with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, h3.le⟩
      · exact ⟨h1, h2, h3.le⟩
  have hle_le : (μI.prod μI) Sle ≤ (μI.prod μI) Slt + (μI.prod μI) Seq := by
    rw [hunion]; exact measure_union_le Slt Seq
  have hlt_le : (μI.prod μI) Slt ≤ (μI.prod μI) Sle :=
    measure_mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.le⟩
  rw [hSeq_zero, add_zero] at hle_le
  exact le_antisymm (hle_le.trans_eq (unifSq_triangle_lt hc0 hc1))
    ((unifSq_triangle_lt hc0 hc1).symm.trans_le hlt_le)

theorem diskProd_unitBall4 :
    (diskProb.prod diskProb) unitBall4 = ENNReal.ofReal (1 / 2) := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  haveI : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  let Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ × ℝ := Prod.map sqNorm2 sqNorm2
  have hmap : (diskProb.prod diskProb).map Φ = μI.prod μI := by
    have h := Measure.map_prod_map diskProb diskProb measurable_sqNorm2 measurable_sqNorm2
    rw [diskProb_map_sqNorm2] at h
    exact h.symm
  let E : Set (ℝ × ℝ) := {q | 0 < q.1 + q.2 ∧ q.1 + q.2 ≤ 1 ∧ q.1 ≤ 1 * (q.1 + q.2)}
  let E0 : Set (ℝ × ℝ) := {q | q.1 + q.2 ≤ 1}
  have hE0_meas : MeasurableSet E0 := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hpre : Φ ⁻¹' E0 = unitBall4 := rfl
  rw [← hpre, ← Measure.map_apply (measurable_sqNorm2.prodMap measurable_sqNorm2) hE0_meas, hmap]
  have hsub : E0 ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ⊆ E ∪ {(0, 0)} := by
    intro ⟨x, y⟩ ⟨hle, ⟨hx0, _⟩, ⟨hy0, _⟩⟩
    by_cases hpos : 0 < x + y
    · exact Or.inl ⟨hpos, hle, by linarith⟩
    · have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      exact Or.inr (by simp [hx, hy])
  have hE_sub : E ⊆ E0 := fun q hq => hq.2.1
  have hge : (μI.prod μI) E ≤ (μI.prod μI) E0 := measure_mono hE_sub
  have hle : (μI.prod μI) E0 ≤ (μI.prod μI) E := by
    have hEq : (μI.prod μI) E0 = (μI.prod μI) (E0 ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
      rw [Measure.prod_restrict, Measure.restrict_apply hE0_meas,
          Measure.restrict_apply (hE0_meas.inter (measurableSet_Icc.prod measurableSet_Icc))]
      congr 1; ext p; simp [and_assoc]
    rw [hEq]
    calc (μI.prod μI) (E0 ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
        ≤ (μI.prod μI) (E ∪ {(0, 0)}) := measure_mono hsub
      _ ≤ (μI.prod μI) E + (μI.prod μI) {(0, 0)} := measure_union_le _ _
      _ = (μI.prod μI) E := by
          have hz : (μI.prod μI) {(0, 0)} = 0 := by
            have : ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
              ext ⟨a, b⟩; simp
            rw [this, Measure.prod_prod]
            have h0 : μI {0} = 0 := by
              rw [Measure.restrict_apply (measurableSet_singleton 0)]
              exact measure_mono_null Set.inter_subset_left (by simp)
            rw [h0, zero_mul]
          rw [hz, add_zero]
  have hE_val := unifSq_triangle_le (c := 1) (by norm_num) le_rfl
  exact le_antisymm (hle.trans_eq hE_val) (hE_val.symm.trans_le hge)

/-- Normalized uniform probability measure on the unit 4-ball `B⁴ ⊂ ℝ² × ℝ²`. -/
def ball4Prob : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  ((volume.prod volume) unitBall4)⁻¹ • (volume.prod volume).restrict unitBall4

private lemma unitBall4_subset_bidisk : unitBall4 ⊆ unitDisk ×ˢ unitDisk := by
  intro ⟨u, v⟩ huv
  change sqNorm2 u + sqNorm2 v ≤ 1 at huv
  exact ⟨by change sqNorm2 u ≤ 1; linarith [sqNorm2_nonneg v],
         by change sqNorm2 v ≤ 1; linarith [sqNorm2_nonneg u]⟩

theorem volume_unitBall4_eq :
    (volume.prod volume : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))) unitBall4 =
    ENNReal.ofReal (1 / 2) * ((volume : Measure (Fin 2 → ℝ)) unitDisk * (volume : Measure (Fin 2 → ℝ)) unitDisk) := by
  have hV_ne : (volume : Measure (Fin 2 → ℝ)) unitDisk ≠ 0 := volume_unitDisk_pos.ne'
  have hV_top : (volume : Measure (Fin 2 → ℝ)) unitDisk ≠ ⊤ := volume_unitDisk_lt_top.ne
  have hinv_top : ((volume : Measure (Fin 2 → ℝ)) unitDisk)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hV_ne
  haveI : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitDisk_lt_top⟩
  have hdp := diskProd_unitBall4
  unfold diskProb at hdp
  rw [smul_prod_smul_ne_top hinv_top _ _ measurableSet_unitBall4, Measure.prod_restrict,
      Measure.restrict_apply measurableSet_unitBall4,
      Set.inter_eq_left.mpr unitBall4_subset_bidisk] at hdp
  have hV2_ne : (volume : Measure (Fin 2 → ℝ)) unitDisk * (volume : Measure (Fin 2 → ℝ)) unitDisk ≠ 0 :=
    mul_ne_zero hV_ne hV_ne
  have hV2_top : (volume : Measure (Fin 2 → ℝ)) unitDisk * (volume : Measure (Fin 2 → ℝ)) unitDisk ≠ ⊤ :=
    ENNReal.mul_ne_top hV_top hV_top
  calc (volume.prod volume) unitBall4
      = ((volume unitDisk)⁻¹ * (volume unitDisk)⁻¹) * (volume.prod volume) unitBall4 *
          (volume unitDisk * volume unitDisk) := by
            rw [← ENNReal.mul_inv (Or.inl hV_ne) (Or.inl hV_top), mul_right_comm,
                ENNReal.inv_mul_cancel hV2_ne hV2_top, one_mul]
    _ = ENNReal.ofReal (1 / 2) * (volume unitDisk * volume unitDisk) := by rw [hdp]

theorem volume_unitBall4_pos :
    0 < (volume.prod volume : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))) unitBall4 := by
  rw [volume_unitBall4_eq]
  exact ENNReal.mul_pos (by norm_num) (ENNReal.mul_pos volume_unitDisk_pos.ne' volume_unitDisk_pos.ne').ne'

theorem volume_unitBall4_lt_top :
    (volume.prod volume : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))) unitBall4 < ⊤ := by
  rw [volume_unitBall4_eq]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top volume_unitDisk_lt_top volume_unitDisk_lt_top)

instance : IsProbabilityMeasure ball4Prob := by
  constructor
  unfold ball4Prob
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel volume_unitBall4_pos.ne' volume_unitBall4_lt_top.ne

/-- Exact `ball4Prob` measure of `{p | a < ‖p.1‖² / (‖p.1‖² + ‖p.2‖²) < b}` is `b - a`
for all `0 ≤ a ≤ b ≤ 1`! -/
theorem ball4Prob_ratio_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ball4Prob.real {p | 0 < sqNorm2 p.1 + sqNorm2 p.2 ∧
      a * (sqNorm2 p.1 + sqNorm2 p.2) < sqNorm2 p.1 ∧
      sqNorm2 p.1 < b * (sqNorm2 p.1 + sqNorm2 p.2)} = b - a := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  haveI : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  haveI : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitDisk_lt_top⟩
  let Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ × ℝ := Prod.map sqNorm2 sqNorm2
  have hmap : (diskProb.prod diskProb).map Φ = μI.prod μI := by
    have h := Measure.map_prod_map diskProb diskProb measurable_sqNorm2 measurable_sqNorm2
    rw [diskProb_map_sqNorm2] at h; exact h.symm
  let A : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    {p | 0 < sqNorm2 p.1 + sqNorm2 p.2 ∧
      a * (sqNorm2 p.1 + sqNorm2 p.2) < sqNorm2 p.1 ∧
      sqNorm2 p.1 < b * (sqNorm2 p.1 + sqNorm2 p.2)}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const ((measurable_sqNorm2.comp measurable_fst).add (measurable_sqNorm2.comp measurable_snd))).inter
      ((measurableSet_lt (measurable_const.mul ((measurable_sqNorm2.comp measurable_fst).add (measurable_sqNorm2.comp measurable_snd)))
        (measurable_sqNorm2.comp measurable_fst)).inter
       (measurableSet_lt (measurable_sqNorm2.comp measurable_fst)
        (measurable_const.mul ((measurable_sqNorm2.comp measurable_fst).add (measurable_sqNorm2.comp measurable_snd)))))
  have hsub : A ∩ unitBall4 ⊆ unitDisk ×ˢ unitDisk :=
    Set.inter_subset_right.trans unitBall4_subset_bidisk
  have hinv_top : ((volume : Measure (Fin 2 → ℝ)) unitDisk)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr volume_unitDisk_pos.ne'
  have hdp_eq : (diskProb.prod diskProb) (A ∩ unitBall4) =
      ((volume : Measure (Fin 2 → ℝ)) unitDisk * (volume : Measure (Fin 2 → ℝ)) unitDisk)⁻¹ *
      (volume.prod volume) (A ∩ unitBall4) := by
    unfold diskProb
    rw [smul_prod_smul_ne_top hinv_top _ _ (hA.inter measurableSet_unitBall4),
        Measure.prod_restrict, Measure.restrict_apply (hA.inter measurableSet_unitBall4),
        Set.inter_eq_left.mpr hsub,
        ENNReal.mul_inv (Or.inl volume_unitDisk_pos.ne') (Or.inl volume_unitDisk_lt_top.ne)]
  let Eab : Set (ℝ × ℝ) := {q | 0 < q.1 + q.2 ∧ q.1 + q.2 ≤ 1 ∧ a * (q.1 + q.2) < q.1 ∧ q.1 < b * (q.1 + q.2)}
  let Eb : Set (ℝ × ℝ) := {q | 0 < q.1 + q.2 ∧ q.1 + q.2 ≤ 1 ∧ q.1 < b * (q.1 + q.2)}
  let Ea : Set (ℝ × ℝ) := {q | 0 < q.1 + q.2 ∧ q.1 + q.2 ≤ 1 ∧ q.1 ≤ a * (q.1 + q.2)}
  have hEab_meas : MeasurableSet Eab :=
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
        ((measurableSet_lt (measurable_const.mul (measurable_fst.add measurable_snd)) measurable_fst).inter
         (measurableSet_lt measurable_fst (measurable_const.mul (measurable_fst.add measurable_snd)))))
  have hEa_meas : MeasurableSet Ea :=
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
       (measurableSet_le measurable_fst (measurable_const.mul (measurable_fst.add measurable_snd))))
  have hpre : Φ ⁻¹' Eab = A ∩ unitBall4 := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, Eab, A, unitBall4, Φ,
      Prod.map_apply, Set.mem_setOf_eq]; tauto
  have hEab_val : (μI.prod μI) Eab = ENNReal.ofReal ((b - a) / 2) := by
    by_cases heq : a = b
    · subst heq
      have hemp : Eab = ∅ := by
        ext q; simp only [Eab, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ h1 h2; linarith
      rw [hemp, measure_empty, sub_self, zero_div, ENNReal.ofReal_zero]
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hEa_sub : Ea ⊆ Eb := fun q ⟨hpos, hle1, hqa⟩ =>
        ⟨hpos, hle1, lt_of_le_of_lt hqa (mul_lt_mul_of_pos_right hlt hpos)⟩
      have hdiff : Eab = Eb \ Ea := by
        ext q; simp only [Eab, Eb, Ea, Set.mem_diff, Set.mem_setOf_eq]
        constructor
        · intro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h4⟩, fun h => not_le.mpr h3 h.2.2⟩
        · intro ⟨⟨h1, h2, h4⟩, hnot⟩
          refine ⟨h1, h2, lt_of_not_ge fun hle => hnot ⟨h1, h2, hle⟩, h4⟩
      rw [hdiff, measure_diff hEa_sub hEa_meas.nullMeasurableSet (measure_ne_top _ _),
          unifSq_triangle_lt (ha.trans hab) hb, unifSq_triangle_le ha (hab.trans hb),
          ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
  have hdp_val : (diskProb.prod diskProb) (A ∩ unitBall4) = ENNReal.ofReal ((b - a) / 2) := by
    rw [← hpre, ← Measure.map_apply (measurable_sqNorm2.prodMap measurable_sqNorm2) hEab_meas, hmap, hEab_val]
  have hball_A : ball4Prob A = ENNReal.ofReal (b - a) := by
    unfold ball4Prob
    rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, volume_unitBall4_eq,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), mul_assoc, ← hdp_eq, hdp_val,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 2)⁻¹)]
    congr 1; ring
  rw [Measure.real, hball_A, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- `actR4 W` preserves `ball4Prob` for EVERY unitary `W ∈ U(2)`! -/
theorem actR4_ball4Prob_preserving (W : Gate Qubit) :
    MeasurePreserving (actR4 W) ball4Prob ball4Prob := by
  have hmp := actR4_measurePreserving W
  have hpre_ball : actR4 W ⁻¹' unitBall4 = unitBall4 := by
    ext p; simp only [Set.mem_preimage, unitBall4, Set.mem_setOf_eq, actR4_preserves_norm]
  refine ⟨hmp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold ball4Prob
  rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (hs.preimage hmp.measurable),
      Measure.restrict_apply hs, smul_eq_mul, smul_eq_mul]
  congr 1
  have hinter : actR4 W ⁻¹' s ∩ unitBall4 = actR4 W ⁻¹' (s ∩ unitBall4) := by
    rw [Set.preimage_inter, hpre_ball]
  rw [hinter, ← Measure.map_apply hmp.measurable (hs.inter measurableSet_unitBall4), hmp.map_eq]

/-! ## 5. Fubini Bridge: `haarU2` First Column Law = `ball4Prob` Normalized Vector Law -/

/-- Explicit unitary `U_v ∈ U(2)` mapping `e₀ = (1, 0)` to `v / ‖v‖` for any nonzero `v ∈ ℝ² × ℝ²`. -/
def unitizeGate (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Gate Qubit :=
  let r := Real.sqrt (sqNorm2 p.1 + sqNorm2 p.2)
  if h : r = 0 then 1 else
  let z0 : ℂ := ⟨p.1 0 / r, p.1 1 / r⟩
  let z1 : ℂ := ⟨p.2 0 / r, p.2 1 / r⟩
  ⟨Matrix.of ![![z0, -star z1], ![z1, star z0]], by
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    have hnorm : sqNorm2 p.1 + sqNorm2 p.2 = r ^ 2 :=
      (Real.sq_sqrt (add_nonneg (sqNorm2_nonneg p.1) (sqNorm2_nonneg p.2))).symm
    have hz : starRingEnd ℂ z0 * z0 + starRingEnd ℂ z1 * z1 = 1 := by
      apply Complex.ext
      · simp only [z0, z1, Complex.add_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.one_re, neg_mul, sub_neg_eq_add]
        have : p.1 0 ^ 2 + p.1 1 ^ 2 + (p.2 0 ^ 2 + p.2 1 ^ 2) = r ^ 2 := hnorm
        field_simp [hr_pos.ne']
        nlinarith
      · simp [z0, z1]; ring
    have hz' : z0 * starRingEnd ℂ z0 + z1 * starRingEnd ℂ z1 = 1 := by
      simpa only [mul_comm] using hz
    rw [unitary.mem_iff]
    constructor <;> (
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.star_def]
         try linear_combination hz
         try linear_combination hz'
         try ring))⟩

theorem actR4_unitizeGate_e0 (W : Gate Qubit) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (hp : 0 < sqNorm2 p.1 + sqNorm2 p.2) :
    sqNorm2 (actR4 W p).1 = (sqNorm2 p.1 + sqNorm2 p.2) * ‖(W * unitizeGate p).val 0 0‖ ^ 2 := by
  let r := Real.sqrt (sqNorm2 p.1 + sqNorm2 p.2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hp
  have hr_sq : r ^ 2 = sqNorm2 p.1 + sqNorm2 p.2 := Real.sq_sqrt hp.le
  have hUg : (unitizeGate p).val 0 0 = ⟨p.1 0 / r, p.1 1 / r⟩ ∧
      (unitizeGate p).val 1 0 = ⟨p.2 0 / r, p.2 1 / r⟩ := by
    unfold unitizeGate
    simp only [show Real.sqrt (sqNorm2 p.1 + sqNorm2 p.2) ≠ 0 from hr_pos.ne', ↓reduceDIte]
    exact ⟨rfl, rfl⟩
  have hentry : (W * unitizeGate p).val 0 0 =
      W.val 0 0 * ⟨p.1 0 / r, p.1 1 / r⟩ + W.val 0 1 * ⟨p.2 0 / r, p.2 1 / r⟩ := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hUg.1, hUg.2]
  have hre : ((W * unitizeGate p).val 0 0).re = (actR4 W p).1 0 / r := by
    rw [hentry]
    simp [actR4, pairToR4, pairToR4Fun, r4ToPairFun, realMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hr_pos.ne']; ring
  have him : ((W * unitizeGate p).val 0 0).im = (actR4 W p).1 1 / r := by
    rw [hentry]
    simp [actR4, pairToR4, pairToR4Fun, r4ToPairFun, realMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hr_pos.ne']; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← hr_sq]
  unfold sqNorm2
  field_simp [hr_pos.ne']; ring

/-- Under `haarU2`, `‖W 0 0‖²` is EXACTLY `Unif[0, 1]` on open intervals `(a, b) ⊆ [0, 1]`! -/
theorem haarU2_entry_sq_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    haarU2.real {W : Gate Qubit | a < ‖W.val 0 0‖ ^ 2 ∧ ‖W.val 0 0‖ ^ 2 < b} = b - a := by
  let S : Set (Gate Qubit) := {W | a < ‖W.val 0 0‖ ^ 2 ∧ ‖W.val 0 0‖ ^ 2 < b}
  let A : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    {p | 0 < sqNorm2 p.1 + sqNorm2 p.2 ∧
      a * (sqNorm2 p.1 + sqNorm2 p.2) < sqNorm2 p.1 ∧
      sqNorm2 p.1 < b * (sqNorm2 p.1 + sqNorm2 p.2)}
  have hcont00 : Continuous fun W : Gate Qubit => ‖W.val 0 0‖ ^ 2 :=
    ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)).norm.pow 2
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hcont00.measurable).inter
      (measurableSet_lt hcont00.measurable measurable_const)
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const ((measurable_sqNorm2.comp measurable_fst).add (measurable_sqNorm2.comp measurable_snd))).inter
      ((measurableSet_lt (measurable_const.mul ((measurable_sqNorm2.comp measurable_fst).add (measurable_sqNorm2.comp measurable_snd)))
        (measurable_sqNorm2.comp measurable_fst)).inter
       (measurableSet_lt (measurable_sqNorm2.comp measurable_fst)
        (measurable_const.mul ((measurable_sqNorm2.comp measurable_fst).add (measurable_sqNorm2.comp measurable_snd)))))
  let F : Gate Qubit × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun q => A.indicator (fun _ => (1 : ℝ)) (actR4 q.1 q.2)
  have hact_cont : Continuous fun q : Gate Qubit × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) => actR4 q.1 q.2 := by
    have hrm : Continuous fun W : Gate Qubit => realMat W.val := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> (
        simp only [realMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        try exact (Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)))
        try exact (Complex.continuous_im.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))).neg
        try exact (Complex.continuous_im.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))))
    refine continuous_r4ToPairFun.comp ?_
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum univ fun j _ => ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp (hrm.comp continuous_fst))).mul
      ((continuous_apply j).comp (continuous_pairToR4Fun.comp continuous_snd))
  have hF_meas : Measurable F :=
    (measurable_const.indicator hA).comp hact_cont.measurable
  have hF_int : Integrable F (haarU2.prod ball4Prob) :=
    bounded_int hF_meas (B := 1) fun q => by dsimp only [F, Set.indicator]; split_ifs <;> norm_num
  have hside1 : ∫ W, (∫ p, F (W, p) ∂ball4Prob) ∂haarU2 = b - a := by
    have hinner : ∀ W : Gate Qubit, ∫ p, F (W, p) ∂ball4Prob = b - a := by
      intro W
      have hmp := actR4_ball4Prob_preserving W
      let eqW : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
        { toFun := actR4 W
          invFun := actR4 (star W)
          left_inv := fun p => by
            simp only [actR4, MeasurableEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
              ← realMat_mul, unitary.coe_star, W.prop.1, realMat_one, Matrix.one_mulVec,
              MeasurableEquiv.symm_apply_apply]
          right_inv := fun p => by
            simp only [actR4, MeasurableEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
              ← realMat_mul, unitary.coe_star, W.prop.2, realMat_one, Matrix.one_mulVec,
              MeasurableEquiv.symm_apply_apply]
          measurable_toFun := hmp.measurable
          measurable_invFun := (actR4_ball4Prob_preserving (star W)).measurable }
      change ∫ p, A.indicator (1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (eqW p) ∂ball4Prob = b - a
      rw [hmp.integral_comp' (f := eqW) (g := A.indicator (1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)),
          integral_indicator_one hA]
      exact ball4Prob_ratio_Ioo ha hab hb
    simp_rw [hinner]
    simp
  have hzero_ball : ball4Prob {p | ¬ (0 < sqNorm2 p.1 + sqNorm2 p.2)} = 0 := by
    have hsub : {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | ¬ (0 < sqNorm2 p.1 + sqNorm2 p.2)} ⊆ {(0, 0)} := by
      intro ⟨u, v⟩ hnot
      have hle : u 0 ^ 2 + u 1 ^ 2 + (v 0 ^ 2 + v 1 ^ 2) ≤ 0 := not_lt.mp hnot
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (v 0), sq_nonneg (v 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (v 0), sq_nonneg (v 1)]
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor <;> (funext i; fin_cases i <;> simp [hu0, hu1, hv0, hv1])
    refine measure_mono_null hsub ?_
    unfold ball4Prob
    rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _), smul_eq_mul]
    have hz : (volume.prod volume : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))) ({(0, 0)} ∩ unitBall4) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      have : ({((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ))} : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
          ({0} : Set (Fin 2 → ℝ)) ×ˢ ({0} : Set (Fin 2 → ℝ)) := by ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod]
      simp
    rw [hz, mul_zero]
  have hside2 : ∫ p, (∫ W, F (W, p) ∂haarU2) ∂ball4Prob = haarU2.real S := by
    have hae : ∀ᵐ p ∂ball4Prob, ∫ W, F (W, p) ∂haarU2 = haarU2.real S := by
      have hp_pos : ∀ᵐ p ∂ball4Prob, 0 < sqNorm2 p.1 + sqNorm2 p.2 := by
        rw [ae_iff]; exact hzero_ball
      refine hp_pos.mono fun p hp => ?_
      let rEq : Gate Qubit ≃ᵐ Gate Qubit := (Homeomorph.mulRight (unitizeGate p)).toMeasurableEquiv
      have heq_fn : (fun W : Gate Qubit => F (W, p)) =
          fun W => S.indicator (fun _ => (1 : ℝ)) (rEq W) := by
        funext W
        dsimp only [F, Set.indicator]
        have hiff : actR4 W p ∈ A ↔ rEq W ∈ S := by
          change (0 < sqNorm2 (actR4 W p).1 + sqNorm2 (actR4 W p).2 ∧
              a * (sqNorm2 (actR4 W p).1 + sqNorm2 (actR4 W p).2) < sqNorm2 (actR4 W p).1 ∧
              sqNorm2 (actR4 W p).1 < b * (sqNorm2 (actR4 W p).1 + sqNorm2 (actR4 W p).2)) ↔
            (a < ‖(W * unitizeGate p).val 0 0‖ ^ 2 ∧ ‖(W * unitizeGate p).val 0 0‖ ^ 2 < b)
          rw [actR4_preserves_norm W p, actR4_unitizeGate_e0 W p hp]
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨lt_of_mul_lt_mul_left (by linarith) hp.le,
                   lt_of_mul_lt_mul_left (by linarith) hp.le⟩
          · rintro ⟨h1, h2⟩
            exact ⟨hp, by nlinarith, by nlinarith⟩
        by_cases h : actR4 W p ∈ A
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      rw [heq_fn]
      have hmp : MeasurePreserving rEq haarU2 haarU2 :=
        measurePreserving_mul_right haarU2 (unitizeGate p)
      change ∫ W, S.indicator (1 : Gate Qubit → ℝ) (rEq W) ∂haarU2 = haarU2.real S
      rw [hmp.integral_comp' (g := S.indicator (1 : Gate Qubit → ℝ)), integral_indicator_one hS]
    rw [integral_congr_ae hae]
    simp
  rw [← hside2, ← hside1]
  exact (MeasureTheory.integral_integral_swap hF_int).symm

/-! ## 6. Spectral Diagonalization of `b · σ` and `UniformProjection haarU2 dirU2` -/

/-- Exact uniform projection theorem (`UniformProjection haarU2 dirU2`) for EVERY `b ∈ ℝ³ \ {0}`! -/
theorem uniformProjection_dirU2 : UniformProjection haarU2 dirU2 := by
  intro b hb l u _
  let r := radius b
  have hr_pos : 0 < r := hb
  let H : Mat Qubit := ∑ k : Fin 3, ((b k : ℝ) : ℂ) • sigma k
  have hH_herm : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [H, Fin.sum_univ_three, sigma, pauli, Complex.star_def]; try ring)
  let U0 : Gate Qubit := ⟨(hH_herm.eigenvectorUnitary : Mat Qubit), hH_herm.eigenvectorUnitary.prop⟩
  let R : Gate Qubit :=
    if hH_herm.eigenvalues 0 < hH_herm.eigenvalues 1 then pauliXGate * star U0 else star U0
  have hR_diag : R.val * H * star R.val = ((r : ℝ) : ℂ) • sigma 2 := by
    have hspec : H = U0.val * Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * star U0.val :=
      hH_herm.spectral_theorem
    have hbase : star U0.val * H * U0.val =
        Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) := by
      calc star U0.val * H * U0.val
          = star U0.val * (U0.val * Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * star U0.val) * U0.val :=
              congrArg (fun X => star U0.val * X * U0.val) hspec
        _ = (star U0.val * U0.val) * Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * (star U0.val * U0.val) := by
              simp only [mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) := by
              rw [U0.prop.1, one_mul, mul_one]
    let ev0 := max (hH_herm.eigenvalues 0) (hH_herm.eigenvalues 1)
    let ev1 := min (hH_herm.eigenvalues 0) (hH_herm.eigenvalues 1)
    have hR_raw : R.val * H * star R.val = Matrix.diagonal ![(ev0 : ℂ), (ev1 : ℂ)] := by
      dsimp only [R, ev0, ev1]
      split_ifs with hlt
      · rw [max_eq_right hlt.le, min_eq_left hlt.le]
        have hmul : (pauliXGate * star U0).val * H * star (pauliXGate * star U0).val =
            pauli 1 * (star U0.val * H * U0.val) * pauli 1 := by
          simp only [Submonoid.coe_mul, unitary.coe_star, Matrix.star_mul, star_star, pauliXGate,
            pauli_star, mul_assoc]
        rw [hmul, hbase]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauli, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · have hge : hH_herm.eigenvalues 1 ≤ hH_herm.eigenvalues 0 := le_of_not_gt hlt
        rw [max_eq_left hge, min_eq_right hge]
        have hmul : (star U0).val * H * star (star U0).val = star U0.val * H * U0.val := by
          simp only [unitary.coe_star, star_star]
        rw [hmul, hbase]
        ext i j; fin_cases i <;> fin_cases j <;> simp
    have htr : ev0 + ev1 = 0 := by
      have h1 : (Matrix.diagonal ![(ev0 : ℂ), (ev1 : ℂ)]).trace = H.trace := by
        rw [← hR_raw, Matrix.trace_mul_cycle, R.prop.1, one_mul]
      have hHtr : H.trace = 0 := by
        simp [H, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two, sigma, pauli]
      rw [hHtr] at h1
      have hre := congrArg Complex.re h1
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre
    have hsq : ev0 ^ 2 + ev1 ^ 2 = 2 * r ^ 2 := by
      have h1 : (Matrix.diagonal ![(ev0 : ℂ), (ev1 : ℂ)] *
          Matrix.diagonal ![(ev0 : ℂ), (ev1 : ℂ)]).trace = (H * H).trace := by
        rw [← hR_raw]; exact trace_conj_sq R H
      have hH2 : (H * H).trace.re = 2 * r ^ 2 := by
        have hr2 : r ^ 2 = ∑ k : Fin 3, b k ^ 2 := Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)
        rw [hr2]
        simp [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          sigma, pauli]
        ring
      have hre := congrArg Complex.re h1
      rw [hH2] at hre
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq] using hre
    have hev0 : ev0 = r := by
      have hle : ev1 ≤ ev0 := min_le_max
      have hsq0 : ev0 ^ 2 = r ^ 2 := by nlinarith
      nlinarith [sq_nonneg (ev0 - r)]
    have hev1 : ev1 = -r := by linarith
    rw [hR_raw, hev0, hev1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigma, pauli]
  have hdot_rot : ∀ W : Gate Qubit, dot3 b (dirU2 W) = r * dirU2 (W * star R) 2 := by
    intro W
    have h1 : dot3 b (dirU2 W) = (1 / 2 : ℝ) * (H * (star W.val * sigma 2 * W.val)).trace.re := by
      unfold dot3 dirU2 H
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      apply sum_congr rfl; intro k _
      rw [Matrix.smul_mul, Matrix.trace_smul]
      simp [smul_eq_mul]; ring
    have hH_eq : H = star R.val * (((r : ℝ) : ℂ) • sigma 2) * R.val := by
      calc H = (star R.val * R.val) * H * (star R.val * R.val) := by rw [R.prop.1, one_mul, mul_one]
        _ = star R.val * (R.val * H * star R.val) * R.val := by simp only [mul_assoc]
        _ = _ := by rw [hR_diag]
    rw [h1, hH_eq]
    have htr_eq : (star R.val * (((r : ℝ) : ℂ) • sigma 2) * R.val *
        (star W.val * sigma 2 * W.val)).trace =
        ((r : ℝ) : ℂ) * (sigma 2 * (star (W * star R).val * sigma 2 * (W * star R).val)).trace := by
      have hconj : star (W * star R).val * sigma 2 * (W * star R).val =
          R.val * (star W.val * sigma 2 * W.val) * star R.val := by
        simp only [Submonoid.coe_mul, unitary.coe_star, Matrix.star_mul, star_star, mul_assoc]
      rw [hconj]
      calc (star R.val * (((r : ℝ) : ℂ) • sigma 2) * R.val * (star W.val * sigma 2 * W.val)).trace
          = (star R.val * ((((r : ℝ) : ℂ) • sigma 2) * (R.val * (star W.val * sigma 2 * W.val)))).trace := by
              simp only [mul_assoc]
        _ = ((((r : ℝ) : ℂ) • sigma 2) * (R.val * (star W.val * sigma 2 * W.val)) * star R.val).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((r : ℝ) : ℂ) • (sigma 2 * (R.val * (star W.val * sigma 2 * W.val) * star R.val))).trace := by
              simp only [Matrix.smul_mul, mul_assoc]
        _ = _ := by rw [Matrix.trace_smul, smul_eq_mul]
    rw [htr_eq]
    unfold dirU2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hpre : {W : Gate Qubit | l < dot3 b (dirU2 W) ∧ dot3 b (dirU2 W) < u} =
      (fun W => W * star R) ⁻¹' {W : Gate Qubit | l < r * dirU2 W 2 ∧ r * dirU2 W 2 < u} := by
    ext W; simp only [Set.mem_preimage, Set.mem_setOf_eq, hdot_rot W]
  have hmp : MeasurePreserving (fun W : Gate Qubit => W * star R) haarU2 haarU2 :=
    measurePreserving_mul_right haarU2 (star R)
  have hmeas_z : Measurable fun W : Gate Qubit => r * dirU2 W 2 :=
    measurable_const.mul ((measurable_pi_apply 2).comp measurable_dirU2)
  have hset_meas : MeasurableSet {W : Gate Qubit | l < r * dirU2 W 2 ∧ r * dirU2 W 2 < u} :=
    (measurableSet_lt measurable_const hmeas_z).inter (measurableSet_lt hmeas_z measurable_const)
  rw [hpre, Measure.real, ← Measure.map_apply hmp.measurable hset_meas, hmp.map_eq]
  let a := max (0 : ℝ) ((l / r + 1) / 2)
  let c := min (1 : ℝ) ((u / r + 1) / 2)
  let T : Set (Gate Qubit) := {W | l < r * dirU2 W 2 ∧ r * dirU2 W 2 < u}
  let Mid : Set (Gate Qubit) := {W | 0 < ‖W.val 0 0‖ ^ 2 ∧ ‖W.val 0 0‖ ^ 2 < 1}
  let Sab : Set (Gate Qubit) := {W | a < ‖W.val 0 0‖ ^ 2 ∧ ‖W.val 0 0‖ ^ 2 < c}
  have hcont00 : Continuous fun W : Gate Qubit => ‖W.val 0 0‖ ^ 2 :=
    ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)).norm.pow 2
  have hMid_meas : MeasurableSet Mid :=
    (measurableSet_lt measurable_const hcont00.measurable).inter
      (measurableSet_lt hcont00.measurable measurable_const)
  have hMid_compl_zero : haarU2 Midᶜ = 0 := by
    have hMid_one : haarU2 Mid = 1 := by
      have hreal := haarU2_entry_sq_Ioo (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
      rw [sub_zero, Measure.real] at hreal
      have hne : haarU2 Mid ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne, hreal, ENNReal.ofReal_one]
    rw [measure_compl hMid_meas (measure_ne_top _ _), measure_univ, hMid_one, tsub_self]
  have hT_inter : T ∩ Mid = Sab := by
    ext W
    simp only [Set.mem_inter_iff, T, Mid, Sab, Set.mem_setOf_eq, dirU2_z W]
    constructor
    · rintro ⟨⟨hl, hu'⟩, h0, h1⟩
      have hl' : (l / r + 1) / 2 < ‖W.val 0 0‖ ^ 2 := by
        have : l / r < 2 * ‖W.val 0 0‖ ^ 2 - 1 := (div_lt_iff₀ hr_pos).mpr (by linarith)
        linarith
      have hu'' : ‖W.val 0 0‖ ^ 2 < (u / r + 1) / 2 := by
        have : 2 * ‖W.val 0 0‖ ^ 2 - 1 < u / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
        linarith
      exact ⟨max_lt h0 hl', lt_min h1 hu''⟩
    · rintro ⟨haW, hWc⟩
      have h0 : 0 < ‖W.val 0 0‖ ^ 2 := lt_of_le_of_lt (le_max_left _ _) haW
      have h1 : ‖W.val 0 0‖ ^ 2 < 1 := lt_of_lt_of_le hWc (min_le_left _ _)
      have hl' : (l / r + 1) / 2 < ‖W.val 0 0‖ ^ 2 := lt_of_le_of_lt (le_max_right _ _) haW
      have hu'' : ‖W.val 0 0‖ ^ 2 < (u / r + 1) / 2 := lt_of_lt_of_le hWc (min_le_right _ _)
      have hl : l < r * (2 * ‖W.val 0 0‖ ^ 2 - 1) := by
        have : l / r < 2 * ‖W.val 0 0‖ ^ 2 - 1 := by linarith
        linarith [(div_lt_iff₀ hr_pos).mp this]
      have hu' : r * (2 * ‖W.val 0 0‖ ^ 2 - 1) < u := by
        have : 2 * ‖W.val 0 0‖ ^ 2 - 1 < u / r := by linarith
        linarith [(lt_div_iff₀ hr_pos).mp this]
      exact ⟨⟨hl, hu'⟩, h0, h1⟩
  have hT_eq_Sab : haarU2.real T = haarU2.real Sab := by
    have hdiff_zero : haarU2 (T \ Mid) = 0 :=
      measure_mono_null (fun W hW => hW.2) hMid_compl_zero
    have hle1 : haarU2 T ≤ haarU2 (T ∩ Mid) + haarU2 (T \ Mid) := by
      have hsub : T ⊆ (T ∩ Mid) ∪ (T \ Mid) := fun W hW => by
        by_cases hM : W ∈ Mid
        · exact Or.inl ⟨hW, hM⟩
        · exact Or.inr ⟨hW, hM⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    rw [hdiff_zero, add_zero, hT_inter] at hle1
    have hle2 : haarU2 Sab ≤ haarU2 T := by
      rw [← hT_inter]; exact measure_mono Set.inter_subset_left
    have heq : haarU2 T = haarU2 Sab := le_antisymm hle1 hle2
    simp only [Measure.real, heq]
  change haarU2.real T = max 0 (min u r - max l (-r)) / (2 * r)
  rw [hT_eq_Sab]
  have hca_eq : max 0 (min u r - max l (-r)) / (2 * r) = max 0 (c - a) := by
    have ha_mul : 2 * r * a = max l (-r) + r := by
      unfold a
      rcases le_total l (-r) with hlr | hlr
      · have hle0 : (l / r + 1) / 2 ≤ 0 := by
          have : l / r ≤ -1 := (div_le_iff₀ hr_pos).mpr (by linarith)
          linarith
        rw [max_eq_left hle0, max_eq_right hlr]; ring
      · have hge0 : 0 ≤ (l / r + 1) / 2 := by
          have : -1 ≤ l / r := (le_div_iff₀ hr_pos).mpr (by linarith)
          linarith
        rw [max_eq_right hge0, max_eq_left hlr]; field_simp [hr_pos.ne']; ring
    have hc_mul : 2 * r * c = min u r + r := by
      unfold c
      rcases le_total u r with hur | hur
      · have hle1 : (u / r + 1) / 2 ≤ 1 := by
          have : u / r ≤ 1 := (div_le_iff₀ hr_pos).mpr (by linarith)
          linarith
        rw [min_eq_right hle1, min_eq_left hur]; field_simp [hr_pos.ne']; ring
      · have hge1 : 1 ≤ (u / r + 1) / 2 := by
          have : 1 ≤ u / r := (le_div_iff₀ hr_pos).mpr (by linarith)
          linarith
        rw [min_eq_left hge1, min_eq_right hur]; ring
    have hdiff : min u r - max l (-r) = 2 * r * (c - a) := by linarith
    rw [hdiff]
    rcases le_total a c with hac | hac
    · have hnn : 0 ≤ 2 * r * (c - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hac)
      rw [max_eq_right hnn, max_eq_right (sub_nonneg.mpr hac)]
      field_simp [hr_pos.ne']
    · have hnp : 2 * r * (c - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hac)
      rw [max_eq_left hnp, max_eq_left (sub_nonpos.mpr hac), zero_div]
  rw [hca_eq]
  rcases le_total a c with hac | hac
  · rw [max_eq_right (sub_nonneg.mpr hac)]
    exact haarU2_entry_sq_Ioo (le_max_left _ _) hac (min_le_left _ _)
  · rw [max_eq_left (sub_nonpos.mpr hac)]
    have hemp : Sab = ∅ := by
      ext W; simp only [Sab, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [hemp, measureReal_empty]

/-! ## 7. Concrete `FinalLayer.AxisLaw haarU2` Instance -/

/-- **Concrete Spherical `AxisLaw` on `U(2)` Haar measure** — every field proved from first
principles with zero axioms and zero `sorry`! -/
def concreteAxisLaw : AxisLaw haarU2 where
  dir := dirU2
  flip := fun W => pauliXGate * W
  symmetric := measurePreserving_mul_left haarU2 pauliXGate
  antipodal := fun b W => by
    unfold dot3
    simp_rw [dirU2_antipodal W, mul_neg, Finset.sum_neg_distrib]
  support := dirU2_support
  cap := cap_of_projection measurable_dirU2 uniformProjection_dirU2

end
end Paper.Seeded.SphereAxis
