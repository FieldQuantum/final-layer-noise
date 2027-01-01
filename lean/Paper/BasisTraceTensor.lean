import Paper.BasisTraceDefs

/-!
# Product operators and the physical noisy state in SM S7

The input density matrix may be entangled. The tensor factorization is
used only for the output rotations, channel Kraus matrices and local
readout effects. In particular the Kraus index type can differ by site.
-/

set_option autoImplicit false
namespace Paper.BasisTrace
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {I : Type}

/-- The rank-one matrix |ψ⟩⟨ψ| in the computational configuration basis. -/
def pureDensity (ψ : State I) : Mat (Config I) :=
  Matrix.of fun a b => ψ a * star (ψ b)

theorem pureDensity_star (ψ : State I) : star (pureDensity ψ) = pureDensity ψ := by
  ext a b
  simp only [pureDensity, Matrix.star_apply, Matrix.of_apply, StarMul.star_mul, star_star]

variable [Fintype I]

/-- Computational matrix of a product of one-qubit operators. -/
def tensor (A : I → Mat Qubit) : Mat (Config I) :=
  Matrix.of fun a b => ∏ i, A i (a i) (b i)

theorem tensor_star (A : I → Mat Qubit) :
    star (tensor A) = tensor (fun i => star (A i)) := by
  ext a b
  simp only [tensor, Matrix.star_apply, Matrix.of_apply, star_prod]

theorem tensor_one :
    tensor (fun _ : I => (1 : Mat Qubit)) = 1 := by
  ext a b
  simp only [tensor, Matrix.of_apply, Matrix.one_apply, Fintype.prod_ite_zero,
    prod_const_one, funext_iff]

/-- Tensor product of the actual chosen measurement rotations. -/
def rotation (V : I → Gate Qubit) : Mat (Config I) :=
  tensor fun i => (V i).val

/-- One joint Kraus matrix for a tuple of environment indices. -/
def jointKraus (M : I → QubitChannel) (r : ∀ i, Fin (M i).k) : Mat (Config I) :=
  tensor fun i => (M i).kraus (r i)

variable [DecidableEq I]

theorem tensor_mul (A B : I → Mat Qubit) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext a b
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

/-- The product of local sums expands over the joint tuple of labels. -/
theorem tensor_sum {κ : I → Type} [∀ i, Fintype (κ i)] (A : ∀ i, κ i → Mat Qubit) :
    tensor (fun i => ∑ j, A i j) = ∑ r : (∀ i, κ i), tensor (fun i => A i (r i)) := by
  ext a b
  simp only [tensor, Matrix.of_apply, Matrix.sum_apply, Fintype.prod_sum]

theorem rotation_unitary (V : I → Gate Qubit) :
    star (rotation V) * rotation V = 1 ∧ rotation V * star (rotation V) = 1 := by
  unfold rotation
  rw [tensor_star, tensor_mul, tensor_mul]
  constructor
  · simp only [unitary.coe_star_mul_self, tensor_one]
  · have h (i : I) := (V i).prop.2
    simp only [h, tensor_one]

/-- The joint Kraus representation is trace preserving. -/
theorem jointKraus_tp (M : I → QubitChannel) :
    ∑ r : (∀ i, Fin (M i).k), star (jointKraus M r) * jointKraus M r = 1 := by
  simp only [jointKraus, tensor_star, tensor_mul]
  rw [← tensor_sum (fun i j => star ((M i).kraus j) * (M i).kraus j)]
  simp only [QubitChannel.tp, tensor_one]

/-- Apply all independent channels in the Schrödinger picture. -/
def noisyState (M : I → QubitChannel) (ρ : Mat (Config I)) : Mat (Config I) :=
  ∑ r : (∀ i, Fin (M i).k), jointKraus M r * ρ * star (jointKraus M r)

theorem noisyState_star (M : I → QubitChannel) (ρ : Mat (Config I)) :
    star (noisyState M ρ) = noisyState M (star ρ) := by
  simp only [noisyState, star_sum, Matrix.star_mul, star_star, mul_assoc]

theorem noisyState_trace (M : I → QubitChannel) (ρ : Mat (Config I)) :
    (noisyState M ρ).trace = ρ.trace := by
  rw [noisyState, Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle (jointKraus M _) ρ]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, jointKraus_tp, one_mul]

/-- This identity moves the product of chosen rotations past the
description by output-composed channels, without commuting them through
the original channels. -/
theorem noisyState_rotated (M : I → QubitChannel) (V : I → Gate Qubit)
    (ρ : Mat (Config I)) :
    noisyState (rotated M V) ρ = rotation V * noisyState M ρ * star (rotation V) := by
  have hK (r : ∀ i, Fin (M i).k) :
      jointKraus (rotated M V) r = rotation V * jointKraus M r := by
    rw [rotation, jointKraus, jointKraus, tensor_mul]
    rfl
  unfold noisyState
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [hK, Matrix.star_mul]
  simp only [mul_assoc]

/-- Matrix version of the adjoint-channel product formula. -/
theorem jointKraus_adjoint (M : I → QubitChannel) (A : I → Mat Qubit) :
    (∑ r : (∀ i, Fin (M i).k), star (jointKraus M r) * tensor A * jointKraus M r) =
      tensor (fun i => adjointChannel (M i) (A i)) := by
  simp only [jointKraus, tensor_star, tensor_mul, adjointChannel, tensor_sum]

/-- Duality against a local product observable holds for an arbitrary
input matrix, with no product assumption on its entries. -/
theorem noisyState_dual (M : I → QubitChannel) (ρ : Mat (Config I)) (A : I → Mat Qubit) :
    (tensor A * noisyState M ρ).trace =
      (tensor (fun i => adjointChannel (M i) (A i)) * ρ).trace := by
  rw [← jointKraus_adjoint, noisyState, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Matrix.trace_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle]
  simp only [mul_assoc]

theorem pureDensity_trace (ψ : State I) :
    (pureDensity ψ).trace = (normSqState ψ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply, normSqState,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

/-- Contraction against a pure state gives the usual matrix element. -/
theorem trace_pureDensity (A : Mat (Config I)) (ψ : State I) :
    (A * pureDensity ψ).trace =
      ∑ a : Config I, ∑ b : Config I, star (ψ a) * A a b * ψ b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity, Matrix.of_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Paper.BasisTrace
