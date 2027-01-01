import Paper.EffectPrecision
import Paper.BasisTrace

/-!
# Comparing the true readout and a computed measurement basis

Precompose each channel by a change of input basis so that its effect
has the original eigenvalues and the supplied eigenvectors. On any
entangled pure state the resulting law admits an exact simulation with
the supplied basis and the original replacement probabilities. The
sitewise perturbation theorem now charges only the effect error.
-/

set_option autoImplicit false
namespace Paper.EffectHybrid
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision Paper.Heterogeneous Paper.BasisTrace
noncomputable section

/-- A computational tool for the comparison. The physical channel reads
the qubit after an additional input rotation. -/
def precompose (N : QubitChannel) (V : Gate Qubit) : QubitChannel where
  k := N.k
  kraus r := N.kraus r * V.val
  tp := by
    calc
      _ = star V.val * (∑ r, star (N.kraus r) * N.kraus r) * V.val := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun r _ => ?_
        simp only [Matrix.star_mul, mul_assoc]
      _ = 1 := by rw [N.tp, mul_one, V.prop.1]

theorem effect0_precompose (N : QubitChannel) (V : Gate Qubit) :
    effect0 (precompose N V) = star V.val * effect0 N * V.val := by
  unfold effect0 adjointChannel
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp only [precompose, Matrix.star_mul, mul_assoc]

/-- Change of input coordinates from the exact diagonalizer to W. -/
def align (N : QubitChannel) (W : Gate Qubit) : Gate Qubit :=
  star (eigenUnitary N) * W

theorem align_spec (N : QubitChannel) (W : Gate Qubit) :
    eigenUnitary N * align N W = W := by
  apply Subtype.ext
  change (eigenUnitary N).val * (star (eigenUnitary N).val * W.val) = W.val
  rw [← mul_assoc, (eigenUnitary N).prop.2, one_mul]

/-- Actual CPTP comparator with the original ordered spectrum. -/
def comparator (N : QubitChannel) (W : Gate Qubit) : QubitChannel :=
  precompose N (align N W)

theorem effect0_comparator (N : QubitChannel) (W : Gate Qubit) :
    effect0 (comparator N W) = spectral W (lamHi N) (lamLo N) := by
  rw [comparator, effect0_precompose, original N]
  have h (U V : Gate Qubit) (a b : ℝ) :
      star V.val * spectral U a b * V.val = spectral (U * V) a b := by
    change _ = star (U.val * V.val) * _ * (U.val * V.val)
    simp only [spectral, Matrix.star_mul, mul_assoc]
  rw [h, align_spec]

theorem comparator_rates (N : QubitChannel) (W : Gate Qubit) :
    gammaEff (comparator N W) = gammaEff N ∧ fillBias (comparator N W) = fillBias N := by
  obtain ⟨hh, hl⟩ := eigenvalues_of_conjugate (comparator N W) N (align N W)
    (effect0_precompose _ _)
  simp only [gammaEff, fillBias, hh, hl, and_self]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem noisyState_precompose (M : I → QubitChannel) (V : I → Gate Qubit)
    (ρ : Mat (Config I)) :
    noisyState (fun i => precompose (M i) (V i)) ρ =
      noisyState M (rotation V * ρ * star (rotation V)) := by
  have hK (r : ∀ i, Fin (M i).k) :
      jointKraus (fun i => precompose (M i) (V i)) r = jointKraus M r * rotation V := by
    rw [rotation, jointKraus, jointKraus, tensor_mul]
    rfl
  unfold noisyState
  refine sum_congr rfl fun r _ => ?_
  rw [hK, Matrix.star_mul]
  simp only [mul_assoc]

theorem hybrid_precompose (M : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I) :
    hybridNoisyBorn (fun i => precompose (M i) (V i)) ψ =
      hybridNoisyBorn M (applyAllSingles V ψ) := by
  funext x
  rw [← computational_entry, noisyState_precompose, rotation_pureDensity, computational_entry]

theorem rotation_mulVec (V : I → Gate Qubit) (ψ : State I) :
    rotation V *ᵥ ψ = applyAllSingles V ψ := by
  funext x
  exact (applyAllSingles_apply V ψ x).symm

theorem applyAllSingles_mul (U V : I → Gate Qubit) (ψ : State I) :
    applyAllSingles U (applyAllSingles V ψ) = applyAllSingles (fun i => U i * V i) ψ := by
  rw [← rotation_mulVec, ← rotation_mulVec, ← rotation_mulVec, mulVec_mulVec]
  simp only [rotation, tensor_mul]
  rfl

/-- The supplied eigenvectors are used even in a degenerate eigenspace.
The classical kernel uses the original rates and biases. -/
theorem comparator_law (M : I → QubitChannel) (W : I → Gate Qubit) (ψ : State I) :
    hybridNoisyBorn (fun i => comparator (M i) (W i)) ψ =
      push (bornProb (applyAllSingles W ψ))
        (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i))) := by
  unfold comparator
  rw [hybrid_precompose, hybridNoisyBorn_eq_product, applyAllSingles_mul]
  simp only [align_spec]

/-- Nonuniform errors add in total variation for every normalized
entangled input, independently of the number of Kraus operators. -/
theorem tv_le_sum (M : I → QubitChannel) (W : I → Gate Qubit) {ν : I → ℝ}
    (h : ∀ i, Close (effect0 (M i)) (spectral (W i) (lamHi (M i)) (lamLo (M i))) (ν i))
    (ψ : State I) (hψ : normSqState ψ = 1) :
    tv (hybridNoisyBorn M ψ) (push (bornProb (applyAllSingles W ψ))
      (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i)))) ≤ ∑ i, ν i := by
  rw [← comparator_law]
  apply hybridNoisyBorn_tv_perturbation _ _ _ hψ
  intro i v
  rw [effect0_comparator]
  exact h i v

/-- S7, cost of changing the local bases while preserving the true
spectrum. This is the nν term of the finite-precision TV estimate. -/
theorem tv_le (M : I → QubitChannel) (W : I → Gate Qubit) {ν : ℝ}
    (h : ∀ i, Close (effect0 (M i)) (spectral (W i) (lamHi (M i)) (lamLo (M i))) ν)
    (ψ : State I) (hψ : normSqState ψ = 1) :
    tv (hybridNoisyBorn M ψ) (push (bornProb (applyAllSingles W ψ))
      (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i)))) ≤
        (Fintype.card I : ℝ) * ν := by
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    tv_le_sum M W (ν := fun _ => ν) h ψ hψ

end
end Paper.EffectHybrid
