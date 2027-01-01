import Paper.ChannelsConcrete
import FinalLayer.Axes

/-!
# Bloch vectors for arbitrary measurement directions (SM S7)

The real matrix and translation below are taken from the actual Kraus channel.
Euclidean lengths use `normSq3` and `radius`. Both sides of the transpose
identity are optimized over the same unit sphere.
-/

set_option autoImplicit false

namespace Paper.BlochRate

open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.HaarMeasure
noncomputable section

/-- Linear part of the Bloch action. -/
def forward (N : QubitChannel) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, blochLinear N i j * u j

/-- Transposed action on the measurement direction. -/
def pull (N : QubitChannel) (v : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i : Fin 3, v i * blochLinear N i j

/-- Replacement rate in direction `v`. The connection to the physical
eigenvalue gap of the rotated measurement is proved in `BlochRateBasis`. -/
def axisRate (N : QubitChannel) (v : Fin 3 → ℝ) : ℝ := 1 - radius (pull N v)

theorem dot_pull (N : QubitChannel) (v u : Fin 3 → ℝ) :
    dot3 (pull N v) u = dot3 v (forward N u) := by
  simp only [dot3, forward, pull, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem normSq3_nonneg (a : Fin 3 → ℝ) : 0 ≤ normSq3 a :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem normSq3_eq_zero {a : Fin 3 → ℝ} : normSq3 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _)).mp h i (mem_univ _))
  · rintro rfl
    simp [normSq3]

theorem radius_sq (a : Fin 3 → ℝ) : radius a ^ 2 = normSq3 a :=
  Real.sq_sqrt (normSq3_nonneg a)

theorem dot_ball (a : Fin 3 → ℝ) {u : Fin 3 → ℝ} (hu : normSq3 u ≤ 1) :
    |dot3 a u| ≤ radius a := by
  have hsq : dot3 a u ^ 2 ≤ normSq3 a * normSq3 u :=
    sum_mul_sq_le_sq_mul_sq univ a u
  have h := hsq.trans (mul_le_of_le_one_right (normSq3_nonneg _) hu)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- A unit direction realizing the upper endpoint also exists for zero
vectors. Only in the nonzero case is any division required. -/
theorem exists_extremal (a : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, normSq3 u = 1 ∧ dot3 a u = radius a := by
  by_cases ha : a = 0
  · subst a
    exact ⟨![0,0,1], by simp [normSq3, Fin.sum_univ_three], by simp [dot3, radius]⟩
  have hp : 0 < normSq3 a := (normSq3_nonneg a).lt_of_ne
    (Ne.symm (mt normSq3_eq_zero.mp ha))
  have hr : 0 < radius a := Real.sqrt_pos.mpr hp
  refine ⟨fun j => a j / radius a, ?_, ?_⟩
  · simp only [normSq3, div_pow, ← Finset.sum_div, radius_sq]
    exact div_self hp.ne'
  · calc
      (∑ j : Fin 3, a j * (a j / radius a)) =
          ∑ j : Fin 3, a j ^ 2 / radius a := by
            apply sum_congr rfl
            intro j _
            ring
      _ = normSq3 a / radius a := (Finset.sum_div _ _ _).symm
      _ = radius a := by rw [← radius_sq, sq, mul_div_cancel_right₀ _ hr.ne']

theorem pull_normSq_le (N : QubitChannel) {v : Fin 3 → ℝ} (hv : normSq3 v = 1) :
    normSq3 (pull N v) + normSq3 (blochShift N) ≤ 1 := by
  obtain ⟨u, hu, he⟩ := exists_extremal (pull N v)
  rw [dot_pull] at he
  have hcs : dot3 v (forward N u) ^ 2 ≤ normSq3 v * normSq3 (forward N u) :=
    sum_mul_sq_le_sq_mul_sq univ v (forward N u)
  rw [he, radius_sq, hv, one_mul] at hcs
  exact (add_le_add hcs le_rfl).trans ((bloch_contraction_and_S55 N).1 u hu)

theorem axisRate_lower (N : QubitChannel) {v : Fin 3 → ℝ} (hv : normSq3 v = 1) :
    1 - Real.sqrt (1 - normSq3 (blochShift N)) ≤ axisRate N v := by
  exact sub_le_sub_left (Real.sqrt_le_sqrt
    (le_sub_iff_add_le.mpr (pull_normSq_le N hv))) _

/-- The physical unit sphere, used in the squared operator norm. -/
abbrev Direction := {v : Fin 3 → ℝ // normSq3 v = 1}

theorem direction_nonempty : Nonempty Direction :=
  ⟨⟨![0,0,1], by simp [normSq3, Fin.sum_univ_three]⟩⟩

/-- Squared Euclidean operator norm, written as the supremum in S7. -/
def opSq (A : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ⨆ u : Direction, normSq3 (A u.val)

private theorem opSq_le_of_dual (A B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hAB : ∀ u v, dot3 (A u) v = dot3 u (B v))
    (hB : ∀ v, normSq3 v = 1 → normSq3 (B v) ≤ 1) :
    opSq A ≤ opSq B := by
  letI := direction_nonempty
  refine ciSup_le fun u => ?_
  obtain ⟨v, hv, he⟩ := exists_extremal (A u.val)
  rw [hAB] at he
  have hcs : dot3 u.val (B v) ^ 2 ≤ normSq3 u.val * normSq3 (B v) :=
    sum_mul_sq_le_sq_mul_sq univ u.val (B v)
  rw [he, radius_sq, u.property, one_mul] at hcs
  have hb : BddAbove (Set.range fun x : Direction => normSq3 (B x.val)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hB _ x.property
  exact hcs.trans (le_ciSup hb (⟨v, hv⟩ : Direction))

theorem opSq_transpose (N : QubitChannel) :
    opSq (pull N) = opSq (forward N) ∧
      opSq (forward N) ≤ 1 - normSq3 (blochShift N) := by
  letI := direction_nonempty
  have hf : ∀ u, normSq3 u = 1 → normSq3 (forward N u) + normSq3 (blochShift N) ≤ 1 :=
    (bloch_contraction_and_S55 N).1
  have ht := normSq3_nonneg (blochShift N)
  refine ⟨le_antisymm (opSq_le_of_dual _ _ (dot_pull N) (fun u hu =>
    (le_add_of_nonneg_right ht).trans (hf u hu))) (opSq_le_of_dual _ _ ?_
      (fun v hv => (le_add_of_nonneg_right ht).trans (pull_normSq_le N hv))), ?_⟩
  · intro u v
    have hcomm : ∀ a b, dot3 a b = dot3 b a := by
      intro a b
      exact sum_congr rfl fun i _ => mul_comm (a i) (b i)
    rw [hcomm, ← dot_pull, hcomm]
  · exact ciSup_le fun u => le_sub_iff_add_le.mpr (hf _ u.property)

/-- Trace and the three real spin expectations determine a Hermitian qubit state. -/
theorem reconstruct (M : Mat Qubit) (hM : M.IsHermitian) (htr : M.trace = 1)
    (v : Fin 3 → ℝ) (hs : ∀ i : Fin 3, (sigma i * M).trace.re = v i) :
    M = blochDensity v := by
  have hdiag : ∀ i, (M i i).im = 0 := by
    intro i
    have h := congrFun (congrFun hM i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
      Complex.conj_im] at h
    linarith
  have h10 : M 1 0 = star (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM 1) 0).symm
  have hsum : (M 0 0).re + (M 1 1).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re htr
  have hx := hs 0
  have hy := hs 1
  have hz := hs 2
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    sigma, pauli, h10, Complex.star_def] at hx hy hz
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [blochDensity, Fin.sum_univ_three, sigma, pauli, h10, hdiag, Complex.star_def] <;>
    linarith

/-- The affine Bloch action follows from the Kraus operator sum, including
the exact normalization of the trace and the translation. -/
theorem apply_blochDensity (N : QubitChannel) (u : Fin 3 → ℝ) :
    applyChannel N (blochDensity u) = blochDensity (forward N u + blochShift N) := by
  apply reconstruct
  · have hstar : star (blochDensity u) = blochDensity u := by
      unfold blochDensity
      rw [star_smul, star_add, star_one, star_sum]
      simp only [star_smul, sigma, pauli_star, Complex.star_def, Complex.conj_ofReal]
    change star (applyChannel N (blochDensity u)) = _
    unfold applyChannel
    rw [star_sum]
    exact sum_congr rfl fun _ _ => by simp only [Matrix.star_mul, star_star, hstar, mul_assoc]
  · have ht := trace_dual N (blochDensity u) 1
    rw [mul_one, show adjointChannel N 1 = 1 by
      unfold adjointChannel
      simpa using N.tp, mul_one] at ht
    rw [ht]
    simp [blochDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.sum_univ_three,
      sigma, pauli]
    ring
  · intro i
    have hlin : applyChannel N (blochDensity u) =
        applyChannel N (((1 / 2 : ℝ) : ℂ) • (1 : Mat Qubit)) +
        ∑ j : Fin 3, (((1 / 2 : ℝ) * u j : ℝ) : ℂ) • applyChannel N (sigma j) := by
      unfold applyChannel blochDensity
      simp only [smul_add, Finset.smul_sum, smul_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      simp [smul_smul]
    rw [hlin, mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_sum, Matrix.trace_sum,
        Complex.re_sum, add_comm, Pi.add_apply]
    apply congrArg (· + blochShift N i)
    refine sum_congr rfl fun _ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [blochLinear, smul_eq_mul]
    ring

theorem blochDensity_injective : Function.Injective blochDensity := by
  have hs : ∀ (u : Fin 3 → ℝ) (i : Fin 3), (sigma i * blochDensity u).trace.re = u i := by
    intro u i
    fin_cases i <;>
      simp [blochDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, sigma, pauli] <;> ring
  intro u v h
  funext i
  rw [← hs u i, ← hs v i, h]

theorem blochShift_eq_zero_iff (N : QubitChannel) :
    blochShift N = 0 ↔ applyChannel N 1 = 1 := by
  have h := apply_blochDensity N 0
  have hzero : forward N 0 = 0 := by ext i; simp [forward]
  have hb : blochDensity 0 = ((1/2 : ℝ) : ℂ) • (1 : Mat Qubit) := by simp [blochDensity]
  have hsc : applyChannel N (((1/2 : ℝ) : ℂ) • (1 : Mat Qubit)) =
      ((1/2 : ℝ) : ℂ) • applyChannel N 1 := by
    unfold applyChannel
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [hzero, zero_add, hb, hsc] at h
  rw [← blochDensity_injective.eq_iff, ← h, hb]
  exact smul_right_inj (show ((1/2 : ℝ) : ℂ) ≠ 0 by norm_num)

/-- Uniform strict positivity for the entire sphere of measurement directions. -/
theorem nonunital_axisRate (N : QubitChannel) (hn : applyChannel N 1 ≠ 1) :
    0 < 1 - Real.sqrt (1 - normSq3 (blochShift N)) ∧
      1 - Real.sqrt (1 - normSq3 (blochShift N)) ≤
        ⨅ v : Direction, axisRate N v.val := by
  letI := direction_nonempty
  have ht : 0 < normSq3 (blochShift N) :=
    (normSq3_nonneg _).lt_of_ne (Ne.symm fun h =>
      hn ((blochShift_eq_zero_iff N).mp (normSq3_eq_zero.mp h)))
  exact ⟨sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith)),
    le_ciInf fun v => axisRate_lower N v.property⟩

/-- Spin-up probability, using a pure output projector when `v` is a unit vector. -/
def positiveOutcome (N : QubitChannel) (v u : Fin 3 → ℝ) : ℝ :=
  (applyChannel N (blochDensity u) * blochDensity v).trace.re

theorem positiveOutcome_eq (N : QubitChannel) (v u : Fin 3 → ℝ) :
    positiveOutcome N v u = (1 + dot3 v (blochShift N) + dot3 (pull N v) u) / 2 := by
  rw [positiveOutcome, apply_blochDensity, dot_pull]
  simp [blochDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.sum_univ_two, sigma, pauli, dot3]
  ring

/-- The admissible probabilities lie between the two antipodal values.
The endpoints are actual evaluations even when the interval is a singleton. -/
theorem probability_width (N : QubitChannel) (v : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, normSq3 u = 1 ∧ normSq3 (-u) = 1 ∧
      positiveOutcome N v u - positiveOutcome N v (-u) = radius (pull N v) ∧
      ∀ x, normSq3 x ≤ 1 →
        positiveOutcome N v (-u) ≤ positiveOutcome N v x ∧
        positiveOutcome N v x ≤ positiveOutcome N v u := by
  obtain ⟨u, hu, he⟩ := exists_extremal (pull N v)
  have hm : dot3 (pull N v) (-u) = -radius (pull N v) := by
    rw [← he]
    simp [dot3, Finset.sum_neg_distrib]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · simpa [normSq3] using hu
  · rw [positiveOutcome_eq, positiveOutcome_eq, hm, he]
    ring
  · intro x hx
    have hb := abs_le.mp (dot_ball (pull N v) hx)
    rw [positiveOutcome_eq, positiveOutcome_eq, positiveOutcome_eq, hm, he]
    constructor <;> linarith

/-- The extremizers may be taken parallel and antiparallel to `Aᵀv`
whenever this vector is nonzero. -/
theorem antipodal_values (N : QubitChannel) {v : Fin 3 → ℝ} (hv : pull N v ≠ 0) :
    let u : Fin 3 → ℝ := fun j => pull N v j / radius (pull N v)
    normSq3 u = 1 ∧
      positiveOutcome N v u = (1 + dot3 v (blochShift N) + radius (pull N v)) / 2 ∧
      positiveOutcome N v (-u) = (1 + dot3 v (blochShift N) - radius (pull N v)) / 2 := by
  intro u
  have hp : 0 < normSq3 (pull N v) := (normSq3_nonneg _).lt_of_ne
    (Ne.symm (mt normSq3_eq_zero.mp hv))
  have hr : 0 < radius (pull N v) := Real.sqrt_pos.mpr hp
  have he : dot3 (pull N v) u = radius (pull N v) := by
    unfold dot3 u
    simp only [← mul_div_assoc, ← sq, ← Finset.sum_div]
    change normSq3 (pull N v) / _ = _
    rw [← radius_sq, sq, mul_div_cancel_right₀ _ hr.ne']
  have hm : dot3 (pull N v) (-u) = -radius (pull N v) := by
    rw [← he]
    simp [dot3, Finset.sum_neg_distrib]
  refine ⟨?_, ?_, ?_⟩
  · simp only [u, normSq3, div_pow, ← Finset.sum_div, radius_sq]
    exact div_self hp.ne'
  · rw [positiveOutcome_eq, he]
  · rw [positiveOutcome_eq, hm, sub_eq_add_neg]

end
end Paper.BlochRate
