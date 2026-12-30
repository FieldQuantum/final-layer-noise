import Paper.EffectPrecision
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Binary effects on arbitrary qubit density matrices

The normalization is the complex trace equation and positivity is matrix
positive semidefiniteness. The extremizers will be actual pure states.
-/

set_option autoImplicit false
namespace Paper.NoiseContent
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (spectral original)
open scoped ComplexOrder Matrix
noncomputable section

def IsState (ρ : Mat Qubit) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def Pure (ρ : Mat Qubit) : Prop := IsState ρ ∧ ρ * ρ = ρ

def expect (M ρ : Mat Qubit) : ℝ := (M * ρ).trace.re

variable {ρ M : Mat Qubit} {a b r : ℝ}

theorem spectral_conj (W : Gate Qubit) (a b : ℝ) :
    W.val * spectral W a b * star W.val = diagonal ![(a : ℂ), (b : ℂ)] := by
  unfold spectral
  simp only [mul_assoc, W.prop.2, mul_one]
  rw [← mul_assoc, W.prop.2, one_mul]

theorem spectral_psd_iff (W : Gate Qubit) (a b : ℝ) :
    (spectral W a b).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b := by
  have hd : (diagonal ![(a : ℂ), (b : ℂ)]).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b := by
    rw [posSemidef_diagonal_iff]
    constructor
    · intro h
      exact ⟨(Complex.nonneg_iff.mp (h 0)).1, (Complex.nonneg_iff.mp (h 1)).1⟩
    · intro h i
      fin_cases i <;> simp [Complex.nonneg_iff, h.1, h.2]
  constructor
  · intro h
    apply hd.mp
    rw [← spectral_conj W]
    exact h.mul_mul_conjTranspose_same W.val
  · intro h
    exact (hd.mpr h).conjTranspose_mul_mul_same W.val

theorem spectral_trace (W : Gate Qubit) (a b : ℝ) :
    (spectral W a b).trace = ((a+b : ℝ) : ℂ) := by
  unfold spectral
  rw [trace_mul_cycle, W.prop.2, one_mul, trace_diagonal, Fin.sum_univ_two, Complex.ofReal_add]
  rfl

theorem spectral_mul (W : Gate Qubit) (a b c d : ℝ) :
    spectral W a b * spectral W c d = spectral W (a*c) (b*d) := by
  let A := diagonal ![(a : ℂ), (b : ℂ)]
  let B := diagonal ![(c : ℂ), (d : ℂ)]
  have h : A * B = diagonal ![((a*c : ℝ) : ℂ), ((b*d : ℝ) : ℂ)] := by
    unfold A B
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change star W.val * A * W.val * (star W.val * B * W.val) = _
  rw [show star W.val * A * W.val * (star W.val * B * W.val) =
    star W.val * (A * (W.val * star W.val) * B) * W.val by simp only [mul_assoc],
    W.prop.2, mul_one, h]
  rfl

theorem spectral_sub (W : Gate Qubit) (a b c d : ℝ) :
    spectral W a b - spectral W c d = spectral W (a-c) (b-d) := by
  unfold spectral
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem spectral_scalar (W : Gate Qubit) (a : ℝ) :
    spectral W a a = (a : ℂ) • (1 : Mat Qubit) := by
  have h : diagonal ![(a : ℂ), (a : ℂ)] = (a : ℂ) • (1 : Mat Qubit) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [spectral, h, Matrix.mul_smul, mul_one, Matrix.smul_mul, W.prop.1]

theorem spectral_state (W : Gate Qubit) (ha : 0 ≤ a) (hb : a ≤ 1) :
    IsState (spectral W a (1-a)) := by
  rw [IsState, spectral_psd_iff, spectral_trace]
  exact ⟨⟨ha,sub_nonneg.mpr hb⟩,by simp⟩

theorem spectral_pure (W : Gate Qubit) :
    Pure (spectral W 1 0) ∧ Pure (spectral W 0 1) := by
  have h1 := spectral_state W zero_le_one le_rfl
  have h0 := spectral_state W le_rfl zero_le_one
  simp only [sub_self, sub_zero] at h1 h0
  exact ⟨⟨h1, by simp [spectral_mul]⟩, ⟨h0, by simp [spectral_mul]⟩⟩

theorem IsState.conj (h : IsState ρ) (W : Gate Qubit) : IsState (W.val * ρ * star W.val) := by
  refine ⟨h.1.mul_mul_conjTranspose_same W.val, ?_⟩
  rw [trace_mul_cycle, W.prop.1, one_mul, h.2]

theorem IsState.diag_nonneg (h : IsState ρ) (i : Qubit) : 0 ≤ (ρ i i).re := by
  have hp := h.1.2 (Pi.single i 1)
  have : 0 ≤ ρ i i := by fin_cases i <;> simpa [Pi.single_apply] using hp
  exact (Complex.nonneg_iff.mp this).1

theorem IsState.diag_sum (h : IsState ρ) : (ρ 0 0).re + (ρ 1 1).re = 1 := by
  simpa [trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re h.2

theorem exists_spectral (h : M.IsHermitian) :
    ∃ (W : Gate Qubit) (a b : ℝ), M = spectral W a b := by
  let U : Gate Qubit := ⟨h.eigenvectorUnitary, h.eigenvectorUnitary.prop⟩
  refine ⟨star U,h.eigenvalues 0,h.eigenvalues 1,?_⟩
  have he : M = U.val * diagonal (RCLike.ofReal ∘ h.eigenvalues) * star U.val :=
    h.spectral_theorem
  have hv : RCLike.ofReal ∘ h.eigenvalues =
      ![(h.eigenvalues 0 : ℂ), (h.eigenvalues 1 : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  refine he.trans ?_
  rw [hv, spectral, unitary.coe_star, star_star]

theorem spectral_expect (W : Gate Qubit) (a b : ℝ) (ρ : Mat Qubit) :
    expect (spectral W a b) ρ =
      a * ((W.val * ρ * star W.val) 0 0).re + b * ((W.val * ρ * star W.val) 1 1).re := by
  let D := diagonal ![(a : ℂ), (b : ℂ)]
  let R := W.val * ρ * star W.val
  have he : (spectral W a b * ρ).trace = (D * R).trace := by
    unfold spectral
    rw [mul_assoc, mul_assoc, trace_mul_comm]
    simp only [R, D, mul_assoc]
  rw [expect, he]
  change (D * R).trace.re = a * (R 0 0).re + b * (R 1 1).re
  simp [D, trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]

theorem expect_convex (W : Gate Qubit) (a b : ℝ) (h : IsState ρ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, expect (spectral W a b) ρ = a*p + b*(1-p) := by
  let R := W.val * ρ * star W.val
  have hR : IsState R := h.conj W
  have hs := hR.diag_sum
  refine ⟨(R 0 0).re, ⟨hR.diag_nonneg 0, by linarith [hR.diag_nonneg 1]⟩, ?_⟩
  rw [spectral_expect, show 1 - (R 0 0).re = (R 1 1).re by linarith]

end
end Paper.NoiseContent
