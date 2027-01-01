import Paper.BasisTraceTensor
import Paper.BasisTraceDepolarizing
import Paper.Heterogeneous
import Paper.ObservableMean

/-!
# Measuring a global observable after local channels

The probability law is defined directly from the diagonal of the rotated
output density matrix. The product-effect formula is derived by trace
duality. This identifies the real-valued classical expectation with the
full complex trace of the physical observable, for every input state.
-/

set_option autoImplicit false
namespace Paper.BasisTrace
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.Heterogeneous
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The element of the computational projective measurement labeled by x. -/
def readoutProjector (x : I → Bool) : I → Mat Qubit :=
  fun i => if x i then proj1 else proj0

private theorem projector_entry (b : Bool) (a c : Qubit) :
    (if b then proj1 else proj0) a c =
      if a = c ∧ a = boolToQubit b then 1 else 0 := by
  cases b <;> fin_cases a <;> fin_cases c <;> simp [proj0, proj1, boolToQubit]

omit [DecidableEq I] in
theorem tensor_projector (x : I → Bool) :
    tensor (readoutProjector x) =
      Matrix.diagonal (fun a : Config I => if a = configBoolEquiv I x then (1 : ℂ) else 0) := by
  ext a b
  simp only [tensor, Matrix.of_apply, readoutProjector, projector_entry,
    Fintype.prod_ite_zero, prod_const_one, forall_and, Matrix.diagonal_apply,
    configBoolEquiv, Equiv.coe_fn_mk, funext_iff, ite_and]

theorem trace_projector (x : I → Bool) (ρ : Mat (Config I)) :
    (tensor (readoutProjector x) * ρ).trace =
      ρ (configBoolEquiv I x) (configBoolEquiv I x) := by
  rw [tensor_projector]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

/-- The product matrix realizes the circuit's one-qubit action on a
pure state. -/
theorem rotation_pureDensity (V : I → Gate Qubit) (ψ : State I) :
    rotation V * pureDensity ψ * star (rotation V) = pureDensity (applyAllSingles V ψ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_apply, pureDensity, Matrix.of_apply,
    applyAllSingles_apply, star_sum, StarMul.star_mul, Finset.sum_mul, Finset.mul_sum,
    rotation, tensor]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The diagonal of the physical output in the computational basis is the
probability specified by its local readout effects. -/
theorem computational_entry (M : I → QubitChannel) (ψ : State I) (x : I → Bool) :
    (noisyState M (pureDensity ψ) (configBoolEquiv I x) (configBoolEquiv I x)).re =
      hybridNoisyBorn M ψ x := by
  rw [← trace_projector x (noisyState M (pureDensity ψ)), noisyState_dual, trace_pureDensity]
  have he (i : I) : adjointChannel (M i) (readoutProjector x i) =
      (if x i then effect1 (M i) else effect0 (M i)) := by
    unfold readoutProjector
    split <;> rfl
  simp only [tensor, Matrix.of_apply, he, hybridNoisyBorn]

/-- The actual target law is measured on the output of the product
channel. No change of input basis is made in its definition. -/
def law (M : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I) (x : I → Bool) : ℝ :=
  let a := configBoolEquiv I x
  ((rotation V * noisyState M (pureDensity ψ) * star (rotation V)) a a).re

/-- Tensor-product readout on the physical noisy state coincides with
the joint effect distribution of the output-composed channels. -/
theorem law_eq_hybrid (M : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I) :
    law M V ψ = hybridNoisyBorn (rotated M V) ψ := by
  funext x
  dsimp only [law]
  rw [← noisyState_rotated, computational_entry]

/-- Operational product readout after rotating into a diagonalizing
basis for the local adjoint effects. -/
theorem law_eq_product (M : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I) :
    law M V ψ =
      push (bornProb (applyAllSingles (fun i => eigenUnitary (rotated M V i)) ψ))
        (productKernel (fun i => gammaEff (rotated M V i)) (fun i => fillBias (rotated M V i))) :=
  (law_eq_hybrid M V ψ).trans (hybridNoisyBorn_eq_product _ _)

theorem law_nonneg (M : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I)
    (x : I → Bool) : 0 ≤ law M V ψ x := by
  rw [law_eq_product]
  exact sum_nonneg fun _ _ => mul_nonneg (bornProb_nonneg _ _)
    (prod_nonneg fun _ _ => (local_stochastic (channel_bounds _).1 (channel_bounds _).2).1 _ _)

theorem law_sum (M : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I) :
    ∑ x, law M V ψ x = normSqState ψ := by
  have he := congrArg Complex.re (noisyState_trace (rotated M V) (pureDensity ψ))
  rw [pureDensity_trace, Complex.ofReal_re, noisyState_rotated] at he
  rw [← he, Matrix.trace, ← Equiv.sum_comp (configBoolEquiv I), Complex.re_sum]
  rfl

theorem circuit_law_sum {L d : ℕ} (M : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    ∑ x, law M V (circuitState L d U) x = 1 := by
  rw [law_sum, circuitState_normSq]

/-- The global observable O_f in S7, expressed in the input coordinates
of the measurement apparatus. -/
def observable (V : I → Gate Qubit) (f : (I → Bool) → ℝ) : Mat (Config I) :=
  star (rotation V) * Matrix.diagonal (fun a => (f ((configBoolEquiv I).symm a) : ℂ)) *
    rotation V

theorem observable_hermitian (V : I → Gate Qubit) (f : (I → Bool) → ℝ) :
    (observable V f).IsHermitian := by
  change star (observable V f) = observable V f
  have hd : star (Matrix.diagonal (fun a => (f ((configBoolEquiv I).symm a) : ℂ))) =
      Matrix.diagonal (fun a => (f ((configBoolEquiv I).symm a) : ℂ)) := by
    ext a b
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [observable, Matrix.star_mul, Matrix.star_mul, hd, star_star, mul_assoc]

theorem trace_eq_law_mean (M : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (f : (I → Bool) → ℝ) :
    (observable V f * noisyState M (pureDensity ψ)).trace =
      (ObservableMean.mean (law M V ψ) f : ℂ) := by
  let ρ := noisyState M (pureDensity ψ)
  let R := rotation V * ρ * star (rotation V)
  let F := Matrix.diagonal (fun a => (f ((configBoolEquiv I).symm a) : ℂ))
  have hs : star R = R := by
    simp only [R, ρ, Matrix.star_mul, star_star, noisyState_star, pureDensity_star, mul_assoc]
  have hr (a : Config I) : ((R a a).re : ℂ) = R a a := by
    apply Complex.conj_eq_iff_re.mp
    simpa only [Matrix.star_apply, Complex.star_def] using congrArg (fun A => A a a) hs
  calc
    _ = (star (rotation V) * (F * (rotation V * ρ))).trace := by
      simp only [observable, F, ρ, mul_assoc]
    _ = (F * R).trace := by rw [Matrix.trace_mul_comm]; simp only [R, mul_assoc]
    _ = _ := by
      rw [Matrix.trace, ← Equiv.sum_comp (configBoolEquiv I), ObservableMean.mean,
        Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [Matrix.diag_apply, F, Matrix.diagonal_mul, Equiv.symm_apply_apply,
        Complex.ofReal_mul]
      change (f x : ℂ) * R _ _ = ((R _ _).re : ℂ) * (f x : ℂ)
      rw [hr, mul_comm]

/-- Exact identification of the S7 estimation target in the coordinates
used by the heterogeneous sampler. The complex trace is real. -/
theorem trace_eq_mean (M : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (f : (I → Bool) → ℝ) :
    (observable V f * noisyState M (pureDensity ψ)).trace =
      (ObservableMean.mean (hybridNoisyBorn (rotated M V) ψ) f : ℂ) := by
  rw [trace_eq_law_mean, law_eq_hybrid]

end
end Paper.BasisTrace
