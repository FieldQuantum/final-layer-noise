import Paper.NoiseContent
import Paper.BlochRateBasis

/-!
# Operational noise content in Bloch coordinates

Exactly the vectors in the closed unit ball describe density matrices.
Thus the range over these vectors is the range over all mixed inputs.
The same statements apply to every unit readout axis.
-/

set_option autoImplicit false
namespace Paper.NoiseContent
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.BlochRate Paper.BasisTrace Paper.HaarMeasure Paper.SphereAxis
open Paper.EffectPrecision (spectral)
open scoped ComplexOrder Matrix
noncomputable section

variable {u v : Fin 3 → ℝ} {ρ : Mat Qubit}

theorem bloch_hermitian (u : Fin 3 → ℝ) : (blochDensity u).IsHermitian := by
  change star (blochDensity u) = blochDensity u
  unfold blochDensity
  rw [star_smul, star_add, star_one, star_sum]
  simp only [star_smul, sigma, pauli_star, Complex.star_def, Complex.conj_ofReal]

theorem bloch_trace (u : Fin 3 → ℝ) : (blochDensity u).trace = 1 := by
  simp [blochDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.sum_univ_three,
    sigma, pauli]
  ring

theorem bloch_square (u : Fin 3 → ℝ) :
    (blochDensity u * blochDensity u).trace.re = (1 + normSq3 u) / 2 := by
  simp [blochDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, sigma, pauli, normSq3]
  ring

theorem bloch_state_iff (u : Fin 3 → ℝ) : IsState (blochDensity u) ↔ normSq3 u ≤ 1 := by
  obtain ⟨W,a,b,h⟩ := exists_spectral (bloch_hermitian u)
  have ht := congrArg Complex.re (bloch_trace u)
  rw [h,spectral_trace,Complex.ofReal_re,Complex.one_re] at ht
  have hs := bloch_square u
  rw [h,spectral_mul,spectral_trace,Complex.ofReal_re] at hs
  rw [IsState, and_iff_left (bloch_trace u), h, spectral_psd_iff]
  have he : 2*(a*b) = (1-normSq3 u)/2 := by nlinarith [congrArg (· ^ 2) ht]
  constructor
  · rintro ⟨ha,hb⟩
    linarith [mul_nonneg ha hb]
  · intro hu
    have hp : 0 ≤ a*b := by linarith
    exact ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg b]⟩

theorem bloch_pure_iff (u : Fin 3 → ℝ) : Pure (blochDensity u) ↔ normSq3 u = 1 := by
  constructor
  · intro h
    have hs := bloch_square u
    rw [h.2, bloch_trace, Complex.one_re] at hs
    linarith
  · intro h
    obtain ⟨V,rfl⟩ := exists_basis h
    have he : blochDensity (dirU2 V) = spectral V 1 0 := by
      rw [← basis_projector, spectral]
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [proj0]
    rw [he]
    exact (spectral_pure V).1

theorem state_iff_bloch (ρ : Mat Qubit) :
    IsState ρ ↔ ∃ u, normSq3 u ≤ 1 ∧ ρ = blochDensity u := by
  constructor
  · intro h
    let u := fun i => (sigma i * ρ).trace.re
    have he := reconstruct ρ h.1.isHermitian h.2 u (fun _ => rfl)
    refine ⟨u,(bloch_state_iff u).mp ?_,he⟩
    rwa [← he]
  · rintro ⟨u,hu,rfl⟩
    exact (bloch_state_iff u).mpr hu

theorem bloch_pure_input (ρ : Mat Qubit) :
    Pure ρ ↔ ∃ u, normSq3 u = 1 ∧ ρ = blochDensity u := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := (state_iff_bloch ρ).mp h.1
    exact ⟨u,(bloch_pure_iff u).mp h,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact (bloch_pure_iff u).mpr hu

def axisReport (N : QubitChannel) (v : Fin 3 → ℝ) (ρ : Mat Qubit) : ℝ :=
  (applyChannel N ρ * blochDensity v).trace.re

theorem axisReport_eq (N : QubitChannel) (V : Gate Qubit) :
    axisReport N (dirU2 V) = report (rotateChannel N V) := by
  funext ρ
  rw [axisReport, trace_dual, report_eq_expect, expect, trace_mul_comm,
    effect0_rotateChannel, basis_projector]

theorem axisReport_bloch (N : QubitChannel) (v u : Fin 3 → ℝ) :
    axisReport N v (blochDensity u) =
      (1 + dot3 v (blochShift N) + dot3 (pull N v) u) / 2 :=
  positiveOutcome_eq N v u

theorem axis_noise_content (N : QubitChannel) (hv : normSq3 v = 1) :
    IsGreatest {g : ℝ | ∃ q, IndependentPart (axisReport N v) g q} (axisRate N v) := by
  obtain ⟨V,rfl⟩ := exists_basis hv
  rw [axisReport_eq, ← show gammaEff (rotateChannel N V) = axisRate N (dirU2 V) from
    gammaEff_rotate N V]
  exact noise_content _

theorem bloch_independent_iff (p : Mat Qubit → ℝ) (g q : ℝ) :
    IndependentPart p g q ↔
      g ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
      ∃ f : (Fin 3 → ℝ) → ℝ, ∀ u, normSq3 u ≤ 1 →
        f u ∈ Set.Icc (0:ℝ) 1 ∧ p (blochDensity u) = (1-g)*f u + g*q := by
  constructor
  · rintro ⟨hg,hq,f,hf⟩
    exact ⟨hg,hq,fun u => f (blochDensity u),fun u hu => hf _ ((bloch_state_iff u).mpr hu)⟩
  · rintro ⟨hg,hq,f,hf⟩
    let vec := fun (ρ : Mat Qubit) i => (sigma i * ρ).trace.re
    refine ⟨hg,hq,fun ρ => f (vec ρ),?_⟩
    intro ρ hρ
    have he := reconstruct ρ hρ.1.isHermitian hρ.2 (vec ρ) (fun _ => rfl)
    obtain ⟨hb,h⟩ := hf (vec ρ) ((bloch_state_iff _).mp (he ▸ hρ))
    exact ⟨hb,(congrArg p he).trans h⟩

theorem bloch_noise_content (N : QubitChannel) (hv : normSq3 v = 1) :
    IsGreatest {g : ℝ | ∃ q, g ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
      ∃ f : (Fin 3 → ℝ) → ℝ, ∀ u, normSq3 u ≤ 1 →
        f u ∈ Set.Icc (0:ℝ) 1 ∧ positiveOutcome N v u = (1-g)*f u + g*q} (axisRate N v) := by
  have h := axis_noise_content N hv
  simp only [bloch_independent_iff] at h
  exact h

end
end Paper.NoiseContent
