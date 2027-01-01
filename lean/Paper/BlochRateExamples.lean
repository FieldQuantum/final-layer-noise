import Paper.BlochRateBasis

/-!
# Amplitude damping and computational dephasing in S7

Evaluate the Bloch matrix directly from the Kraus representation, then use
the actual output basis to compute the measurement rate.
-/

set_option autoImplicit false
namespace Paper.BlochRate
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.HaarMeasure Paper.BasisTrace Paper.SphereAxis
noncomputable section

variable {γ : ℝ}

/-- The diagonal Bloch action and shift of the concrete damping channel. -/
theorem damping_bloch (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    blochLinear (amplitudeDampingChannel γ h0 h1) =
      Matrix.diagonal ![Real.sqrt (1-γ), Real.sqrt (1-γ), 1-γ] ∧
    blochShift (amplitudeDampingChannel γ h0 h1) = ![0,0,γ] := by
  have hγ := Real.mul_self_sqrt h0
  have hγ' := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochLinear, applyChannel, amplitudeDampingChannel, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply, Complex.star_def, Fin.sum_univ_two,
        sigma, pauli, hγ, hγ'] <;> nlinarith
  · funext i
    fin_cases i <;>
      simp [blochShift, applyChannel, amplitudeDampingChannel, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply, Complex.star_def, Fin.sum_univ_two,
        sigma, pauli, hγ, hγ']
    nlinarith

theorem damping_axis (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v : Fin 3 → ℝ) :
    normSq3 (pull (amplitudeDampingChannel γ h0 h1) v) =
      (1-γ) * (v 0 ^ 2 + v 1 ^ 2) + (1-γ)^2 * v 2 ^ 2 := by
  simp [normSq3, pull, (damping_bloch h0 h1).1, Fin.sum_univ_three, mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr h1)]
  ring

/-- Exact rate for a physical output basis, including the two poles. -/
theorem damping_rate (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    gammaEff (rotateChannel (amplitudeDampingChannel γ h0 h1) V) =
      1 - Real.sqrt ((1-γ) * (dirU2 V 0 ^ 2 + dirU2 V 1 ^ 2) + (1-γ)^2 * dirU2 V 2 ^ 2) := by
  rw [gammaEff_rotate, damping_axis]

theorem damping_all_bases (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (V : Gate Qubit) :
    γ / 2 ≤ 1 - Real.sqrt (1-γ) ∧
    1 - Real.sqrt (1-γ) ≤ gammaEff (rotateChannel (amplitudeDampingChannel γ h0 h1) V) ∧
    gammaEff (rotateChannel (amplitudeDampingChannel γ h0 h1) V) ≤ γ := by
  let v := dirU2 V
  have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa only [v, Fin.sum_univ_three] using dirU2_normSq V
  have h0' : 0 ≤ γ * (1-γ) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have ht : (1-γ) * (v 0 ^ 2 + v 1 ^ 2) + (1-γ)^2 * v 2 ^ 2 ≤ 1-γ := by
    nlinarith only [congrArg (fun a => (1-γ) * a) hv, mul_nonneg h0' (sq_nonneg (v 2))]
  have hb : (1-γ)^2 ≤ (1-γ) * (v 0 ^ 2 + v 1 ^ 2) + (1-γ)^2 * v 2 ^ 2 := by
    nlinarith only [congrArg (fun a => (1-γ)^2 * a) hv,
      mul_nonneg h0' (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)))]
  rw [damping_rate]
  refine ⟨?_, sub_le_sub_left (Real.sqrt_le_sqrt ht) 1, ?_⟩
  · have h : Real.sqrt (1-γ) ≤ 1 - γ / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg γ]⟩
    linarith
  · have h := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_sq (sub_nonneg.mpr h1)] at h
    exact sub_le_comm.mp h

variable {p : ℝ}

/-- Apply a random Z with probability `p`. -/
def zDephasing (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : QubitChannel :=
  pauliChannel (1-p) 0 0 p (sub_nonneg.mpr h1) le_rfl le_rfl h0 (by ring)

theorem dephasing_effects (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    effect0 (zDephasing p h0 h1) = proj0 ∧ effect1 (zDephasing p h0 h1) = proj1 := by
  have h : effect0 (zDephasing p h0 h1) = proj0 := by
    have hp : ∀ a : ℝ, 0 ≤ a → (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = a := by
      intro a ha
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [effect0, zDephasing, pauliChannel, adjointChannel, Fin.sum_univ_four,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply,
        Complex.star_def, pauli, proj0, hp p h0, hp _ (sub_nonneg.mpr h1)]
  refine ⟨h, add_left_cancel (a := proj0) ?_⟩
  rw [proj0_add_proj1, ← h, effect0_add_effect1]

/-- Even with entangled inputs, local Z dephasing preserves the complete
computational readout law. -/
theorem dephasing_born {I : Type} [Fintype I] [DecidableEq I]
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (ψ : State I) (x : I → Bool) :
    noisyBorn (zDephasing p h0 h1) ψ x = bornProb ψ x := by
  let y := configBoolEquiv I x
  have hδ : ∀ (a b : Config I),
      (∏ i : I, (if x i then proj1 else proj0) (a i) (b i)) =
        if a = y then (if b = y then (1 : ℂ) else 0) else 0 := by
    intro a b
    have hsite : ∀ i : I, (if x i then proj1 else proj0) (a i) (b i) =
        if a i = y i ∧ b i = y i then (1 : ℂ) else 0 := by
      intro i
      change _ = if a i = boolToQubit (x i) ∧ b i = boolToQubit (x i) then _ else _
      generalize a i = a'
      generalize b i = b'
      cases h : x i <;> fin_cases a' <;> fin_cases b' <;>
        simp [proj0, proj1, boolToQubit]
    simp_rw [hsite]
    split_ifs with ha hb
    · subst a b
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      exact prod_eq_zero (mem_univ i) (if_neg fun h => hi h.2)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      exact prod_eq_zero (mem_univ i) (if_neg fun h => hi h.1)
  rw [noisyBorn, bornProb]
  simp only [(dephasing_effects h0 h1).1, (dephasing_effects h0 h1).2, hδ]
  simp [y, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ite_mul, mul_ite]

end
end Paper.BlochRate
