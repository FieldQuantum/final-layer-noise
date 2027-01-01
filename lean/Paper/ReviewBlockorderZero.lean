import Paper.ReviewBlockorderTensor
import Paper.NoiseContent

/-!
# S5 at zero replacement rate

The determinant estimate for a positive qubit matrix forces vanishing
coherence at either deterministic diagonal.  Applied to the two ordered
spectral projectors this proves the stated individual output identities
before summing them to recover unitality.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Matrix Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (spectral original)
open Paper.NoiseContent (IsState Pure report report_eq_expect expect_spectral_pure
  spectral_mul spectral_pure)
open scoped Matrix ComplexOrder
noncomputable section

variable {ρ : Mat Qubit} {N : QubitChannel}

theorem real_diag (h : ρ.PosSemidef) (i : Qubit) : (ρ i i).im = 0 := by
  have e := congrArg Complex.im (h.isHermitian.apply i i)
  simp only [Complex.star_def,Complex.conj_im] at e
  linarith

theorem offdiag_bound (h : ρ.PosSemidef) :
    ‖ρ 0 1‖^2 ≤ (ρ 0 0).re * (ρ 1 1).re := by
  have hd : 0 ≤ ρ.det := by
    obtain ⟨B,hB⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
    rw [hB,Matrix.det_mul,Matrix.det_conjTranspose]
    exact star_mul_self_nonneg _
  have he := (Complex.nonneg_iff.mp hd).1
  rw [Matrix.det_fin_two,← h.isHermitian.apply 1 0,Complex.star_def,
    Complex.mul_conj',Complex.sub_re,Complex.mul_re,real_diag h 0,zero_mul,
    sub_zero,← Complex.ofReal_pow,Complex.ofReal_re] at he
  exact sub_nonneg.mp he

theorem deterministic_output (h : IsState ρ) :
    ((ρ 0 0).re = 1 → ρ = proj0) ∧ ((ρ 0 0).re = 0 → ρ = proj1) := by
  have hsum := h.diag_sum
  have hb := offdiag_bound h.1
  constructor <;> intro hr
  all_goals
    have hz : ρ 0 1 = 0 := by
      rw [hr] at hb
      apply norm_eq_zero.mp
      nlinarith
    have hz' : ρ 1 0 = 0 := by rw [← h.1.isHermitian.apply 1 0,hz,star_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0,proj1,hz,hz',Complex.ext_iff,real_diag h.1] <;> linarith

theorem output_state (N : QubitChannel) (h : IsState ρ) : IsState (applyChannel N ρ) :=
  ⟨sum_psd _ _ fun r => h.1.mul_mul_conjTranspose_same (N.kraus r),
    (action_trace N ρ).trans h.2⟩

theorem spectral_pair (W : Gate Qubit) :
    spectral W 1 0 * spectral W 0 1 = 0 ∧ spectral W 1 0 + spectral W 0 1 = 1 := by
  constructor
  · rw [spectral_mul,mul_zero,zero_mul]
    simp [NoiseContent.spectral_scalar]
  unfold spectral
  rw [← add_mul,← mul_add]
  have h : diagonal ![((1:ℝ) : ℂ),((0:ℝ) : ℂ)] +
      diagonal ![((0:ℝ) : ℂ),((1:ℝ) : ℂ)] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h,mul_one,W.prop.1]

theorem zero_rate_pure (h : gammaEff N = 0) :
    let W := eigenUnitary N
    let A := spectral W 1 0
    let B := spectral W 0 1
    lamHi N = 1 ∧ lamLo N = 0 ∧ Pure A ∧ Pure B ∧ A * B = 0 ∧ A + B = 1 ∧
      applyChannel N A = proj0 ∧ applyChannel N B = proj1 ∧ applyChannel N 1 = 1 := by
  intro W A B
  obtain ⟨hl,_,hh⟩ := lam_bounds N
  unfold gammaEff rate at h
  have hh' : lamHi N = 1 := by linarith
  have hl' : lamLo N = 0 := by linarith
  obtain ⟨hA,hB⟩ := spectral_pure W
  obtain ⟨ho,hs⟩ := spectral_pair W
  have hr : report N A = 1 ∧ report N B = 0 := by
    rw [report_eq_expect,report_eq_expect,original,hh',hl']
    exact expect_spectral_pure W 1 0
  have h0 := (deterministic_output (output_state N hA.1)).1 hr.1
  have h1 := (deterministic_output (output_state N hB.1)).2 hr.2
  refine ⟨hh',hl',hA,hB,ho,hs,h0,h1,?_⟩
  change action N 1 = 1
  calc
    _ = action N (A + B) := congrArg (action N) hs.symm
    _ = proj0 + proj1 := by rw [map_add]; exact congrArg₂ (· + ·) h0 h1
    _ = 1 := proj0_add_proj1

end
end Paper.ReviewBlockorder
