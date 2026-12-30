import Paper.BasisTrace
import Paper.SquareFarDepol
import Paper.ProductBasis

/-!
# Product covariance and the physical target of the fair-bit sampler

The depolarizing channel commutes with local rotations on the entire
density matrix, including off-diagonal entries. Thus one may use the
prescribed output rotations themselves for the fair-bit sampler. The
argument never selects eigenvectors and works at both endpoint rates.
-/

set_option autoImplicit false
namespace Paper.BasisTrace
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Matrix units testing an entry of the full output operator. -/
private def entryTest (a b : Config I) : I → Mat Qubit :=
  fun i => Matrix.of fun x y => if x = b i ∧ y = a i then 1 else 0

private theorem trace_entryTest (a b : Config I) (ρ : Mat (Config I)) :
    (tensor (entryTest a b) * ρ).trace = ρ a b := by
  have he (x y : Config I) : tensor (entryTest a b) x y =
      if x = b ∧ y = a then 1 else 0 := by
    simp only [tensor, entryTest, Matrix.of_apply, Fintype.prod_ite_zero, prod_const_one,
      forall_and, funext_iff]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, he]
  rw [sum_eq_single b]
  · simp
  · intro c _ hn
    simp [hn]
  · simp

private theorem trace_conjugate (V : I → Gate Qubit) (ρ : Mat (Config I))
    (A : I → Mat Qubit) :
    (tensor A * (rotation V * ρ * star (rotation V))).trace =
      (tensor (fun i => star (V i).val * A i * (V i).val) * ρ).trace := by
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc, rotation,
    tensor_star, tensor_mul, tensor_mul]

/-- Local covariance implies global covariance for any density matrix. -/
theorem noisyState_covariant (M : I → QubitChannel) (V : I → Gate Qubit)
    (h : ∀ (i : I) (A : Mat Qubit),
      adjointChannel (M i) (star (V i).val * A * (V i).val) =
        star (V i).val * adjointChannel (M i) A * (V i).val) (ρ : Mat (Config I)) :
    noisyState M (rotation V * ρ * star (rotation V)) =
      rotation V * noisyState M ρ * star (rotation V) := by
  ext a b
  refine (trace_entryTest a b _).symm.trans (Eq.trans ?_ (trace_entryTest a b _))
  rw [noisyState_dual, trace_conjugate, trace_conjugate, noisyState_dual]
  simp only [h]

/-- Independent depolarization, even at differing rates across sites,
commutes with the full product rotation on any input matrix. -/
theorem noisyState_depolarizing_covariant {γ : I → ℝ}
    (h0 : ∀ i, 0 ≤ γ i) (h1 : ∀ i, γ i ≤ 1)
    (V : I → Gate Qubit) (ρ : Mat (Config I)) :
    let M := fun i => depolarizingChannel (γ i) (h0 i) (h1 i)
    noisyState M (rotation V * ρ * star (rotation V)) =
      rotation V * noisyState M ρ * star (rotation V) := by
  intro M
  exact noisyState_covariant M V (fun i => adjoint_depolarizing_conj (h0 i) (h1 i) (V i)) ρ

/-- Measuring after physical depolarization is exactly equivalent to
depolarizing the Born probabilities of the rotated pure state. -/
theorem law_depolarizing {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : I → Gate Qubit) (ψ : State I) :
    law (fun _ => depolarizingChannel γ h0 h1) V ψ =
      SquareFar.depol γ (bornProb (applyAllSingles V ψ)) := by
  funext x
  dsimp only [law]
  have hm := noisyState_depolarizing_covariant (γ := fun _ : I => γ)
    (fun _ => h0) (fun _ => h1) V (pureDensity ψ)
  dsimp only at hm
  rw [← hm, rotation_pureDensity, computational_entry, hybridNoisyBorn_const,
    SquareFar.noisyBorn_depolarizing]

/-- The physical target of the integer product-basis sampler. -/
theorem law_depolarizing_fill {L : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : Site L → Gate Qubit) (ψ : State (Site L)) :
    law (fun _ => depolarizingChannel γ h0 h1) V ψ =
      FinitePrecision.fill γ (1/2) (Sampler.marginalDist (bornProb (applyAllSingles V ψ))) := by
  rw [law_depolarizing, SquareFar.depol_mask_mixture]
  rfl

end
end Paper.BasisTrace
