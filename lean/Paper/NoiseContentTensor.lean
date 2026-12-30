import Paper.BasisTrace
import Paper.SquareFarExpansion
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# S5. Product readout of an arbitrary mixed, entangled input

The input need only be positive semidefinite. The channel is the matrix
Kraus sum on the full Hilbert space. A Gram decomposition reduces the
identity to the pure-input calculation with no product-state hypothesis.
-/

set_option autoImplicit false
namespace Paper.NoiseContent
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.BasisTrace Paper.Heterogeneous Paper.Sampler
open scoped ComplexOrder Matrix
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Mat (Config I)}
variable {J : Type} [Fintype J]

def measured (ρ : Mat (Config I)) (x : I → Bool) : ℝ :=
  (ρ (configBoolEquiv I x) (configBoolEquiv I x)).re

def rotatedLaw (W : I → Gate Qubit) (ρ : Mat (Config I)) : (I → Bool) → ℝ :=
  measured (rotation W * ρ * star (rotation W))

theorem gram_decomposition (h : ρ.PosSemidef) :
    ∃ ψ : Config I → State I, ρ = ∑ j, pureDensity (ψ j) := by
  obtain ⟨B,hB⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  refine ⟨fun j a => star (B j a),?_⟩
  rw [hB]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, pureDensity,
    Matrix.of_apply, star_star]

omit [Fintype I] [DecidableEq I] in
theorem measured_sum (A : J → Mat (Config I)) (x : I → Bool) :
    measured (∑ j, A j) x = ∑ j, measured (A j) x := by
  simp only [measured, Matrix.sum_apply, Complex.re_sum]

theorem rotated_sum (W : I → Gate Qubit) (ψ : J → State I) (x : I → Bool) :
    rotatedLaw W (∑ j, pureDensity (ψ j)) x = ∑ j, bornProb (applyAllSingles W (ψ j)) x := by
  unfold rotatedLaw
  rw [Matrix.mul_sum, Matrix.sum_mul, measured_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [rotation_pureDensity]
  simp [measured, pureDensity, bornProb, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow]

theorem noisy_sum (M : I → QubitChannel) (A : J → Mat (Config I)) :
    noisyState M (∑ j, A j) = ∑ j, noisyState M (A j) := by
  simp only [noisyState, Matrix.mul_sum, Matrix.sum_mul]
  rw [sum_comm]

theorem measured_noisy_sum (M : I → QubitChannel) (ψ : J → State I) (x : I → Bool) :
    measured (noisyState M (∑ j, pureDensity (ψ j))) x = ∑ j, hybridNoisyBorn M (ψ j) x := by
  rw [noisy_sum, measured_sum]
  exact sum_congr rfl fun j _ => computational_entry M (ψ j) x

theorem rotated_nonneg (W : I → Gate Qubit) (h : ρ.PosSemidef) (x : I → Bool) :
    0 ≤ rotatedLaw W ρ x := by
  obtain ⟨ψ,hψ⟩ := gram_decomposition h
  rw [hψ,rotated_sum]
  exact sum_nonneg fun _ _ => bornProb_nonneg _ _

theorem rotated_total (W : I → Gate Qubit) (h : ρ.trace = 1) : ∑ x, rotatedLaw W ρ x = 1 := by
  have he : (rotation W * ρ * star (rotation W)).trace = 1 := by
    rw [trace_mul_cycle, (rotation_unitary W).1, one_mul, h]
  have hr := congrArg Complex.re he
  rw [trace, ← Equiv.sum_comp (configBoolEquiv I), Complex.re_sum] at hr
  exact hr

theorem measured_product (M : I → QubitChannel) (h : ρ.PosSemidef) :
    measured (noisyState M ρ) =
      push (rotatedLaw (fun i => eigenUnitary (M i)) ρ)
        (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i))) := by
  obtain ⟨ψ,hψ⟩ := gram_decomposition h
  funext x
  rw [hψ,measured_noisy_sum]
  simp only [hybridNoisyBorn_eq_product, push, rotated_sum, Finset.sum_mul]
  rw [sum_comm]

theorem measured_common_mask (M : I → QubitChannel) (h : ρ.PosSemidef)
    {g : ℝ} (hle : ∀ i, g ≤ gammaEff (M i)) :
    measured (noisyState M ρ) =
      maskedLaw g (fun i => gammaEff (M i)) (fun i => fillBias (M i))
        (marginalDist (rotatedLaw (fun i => eigenUnitary (M i)) ρ)) := by
  rw [measured_product M h]
  exact common_mask hle (fun i => (channel_bounds (M i)).1.2) _ _

/-- The full S5 mask expansion with the retained marginal evaluated on the
measurement string. This also covers unnormalized positive input operators. -/
theorem mixed_mask_expansion (N : QubitChannel) (h : ρ.PosSemidef) (x : I → Bool) :
    measured (noisyState (fun _ => N) ρ) x =
      ∑ S : Finset I, gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card I - S.card) *
        marginalDist (rotatedLaw (fun _ => eigenUnitary N) ρ)
          (univ \ S) (Paper.Sampler.restrict (univ \ S) x) *
            ∏ i ∈ S, bit (fillBias N) (x i) := by
  obtain ⟨ψ,hψ⟩ := gram_decomposition h
  rw [hψ,measured_noisy_sum]
  simp only [hybridNoisyBorn_const, SquareFar.mask_expansion_channel]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  unfold marginalDist marginalOn
  simp only [rotated_sum]
  rw [sum_comm]

theorem measured_rotated_product (M : I → QubitChannel) (W : I → Gate Qubit)
    (h : ρ.PosSemidef) :
    rotatedLaw W (noisyState M ρ) =
      push (rotatedLaw (fun i => eigenUnitary (rotated M W i)) ρ)
        (productKernel (fun i => gammaEff (rotated M W i)) (fun i => fillBias (rotated M W i))) := by
  rw [rotatedLaw, ← noisyState_rotated]
  exact measured_product (rotated M W) h

theorem measured_rotated_mask (M : I → QubitChannel) (W : I → Gate Qubit)
    (h : ρ.PosSemidef) {g : ℝ} (hle : ∀ i, g ≤ gammaEff (rotated M W i)) :
    rotatedLaw W (noisyState M ρ) =
      maskedLaw g (fun i => gammaEff (rotated M W i)) (fun i => fillBias (rotated M W i))
        (marginalDist (rotatedLaw (fun i => eigenUnitary (rotated M W i)) ρ)) := by
  rw [rotatedLaw, ← noisyState_rotated]
  exact measured_common_mask (rotated M W) h hle

end
end Paper.NoiseContent
