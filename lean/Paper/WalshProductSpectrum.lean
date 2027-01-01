import Paper.WalshProduct
import Paper.BasisTrace

/-!
# Bounded Hermitian product observables in S7

Each local eigenvector basis is chosen from the observable before
sampling. Multiplying the measured eigenvalues realizes the desired
trace after arbitrary local channels.
-/

set_option autoImplicit false
namespace Paper.WalshProduct

open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open scoped Matrix.L2OpNorm
noncomputable section

/-- Map the orthonormal eigenvectors to computational basis vectors. -/
def spectralGate {A : Mat Qubit} (h : A.IsHermitian) : Gate Qubit :=
  star h.eigenvectorUnitary

theorem spectral_decomposition {A : Mat Qubit} (h : A.IsHermitian) :
    star (spectralGate h).val * diagonal (fun i => (h.eigenvalues i : ℂ)) *
      (spectralGate h).val = A := by
  let U : Mat Qubit := h.eigenvectorUnitary
  change star (star U) * diagonal (fun i => (h.eigenvalues i : ℂ)) * star U = A
  rw [star_star]
  exact h.spectral_theorem.symm

theorem abs_eigenvalue {A : Mat Qubit} (h : A.IsHermitian) (i : Qubit) :
    |h.eigenvalues i| ≤ ‖A‖ := by
  let D : Mat Qubit := diagonal fun j => (h.eigenvalues j : ℂ)
  have hD : ‖A‖ = ‖D‖ := by
    conv_lhs => rw [← spectral_decomposition h]
    rw [CStarRing.norm_mul_mem_unitary _ (spectralGate h).prop,
      CStarRing.norm_mem_unitary_mul _ (unitary.star_mem (spectralGate h).prop)]
  rw [hD]
  simpa [D] using entry_le_opNorm D i i

variable {I : Type}

/-- The fixed local basis rotates each qubit separately. -/
def spectralBasis {A : I → Mat Qubit} (h : ∀ i, (A i).IsHermitian) :
    I → Gate Qubit := fun i => spectralGate (h i)

variable [Fintype I]

def productValue {A : I → Mat Qubit} (h : ∀ i, (A i).IsHermitian)
    (x : I → Bool) : ℝ := ∏ i, (h i).eigenvalues (boolToQubit (x i))

theorem productValue_bound {A : I → Mat Qubit} (h : ∀ i, (A i).IsHermitian)
    (hn : ∀ i, ‖A i‖ ≤ 1) (x : I → Bool) : |productValue h x| ≤ 1 := by
  unfold productValue
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ => (abs_eigenvalue (h i) _).trans (hn i)

theorem tensor_diagonal (a : I → Qubit → ℂ) :
    BasisTrace.tensor (fun i => diagonal (a i)) = diagonal fun x => ∏ i, a i (x i) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [BasisTrace.tensor]
  · simp only [BasisTrace.tensor, of_apply, diagonal_apply, if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

variable [DecidableEq I]

theorem tensor_observable {A : I → Mat Qubit} (h : ∀ i, (A i).IsHermitian) :
    BasisTrace.tensor A = BasisTrace.observable (spectralBasis h) (productValue h) := by
  have hd : diagonal (fun a => (productValue h ((configBoolEquiv I).symm a) : ℂ)) =
      BasisTrace.tensor (fun i => diagonal fun j => ((h i).eigenvalues j : ℂ)) := by
    rw [tensor_diagonal]
    refine congrArg diagonal ?_
    funext x
    rw [productValue, Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    exact congrArg (fun q => ((h i).eigenvalues q : ℂ))
      (congrFun ((configBoolEquiv I).apply_symm_apply x) i)
  rw [BasisTrace.observable, hd, BasisTrace.rotation, BasisTrace.tensor_star,
    BasisTrace.tensor_mul, BasisTrace.tensor_mul]
  refine congrArg BasisTrace.tensor ?_
  exact funext fun i => (spectral_decomposition (h i)).symm

theorem product_trace {A : I → Mat Qubit} (h : ∀ i, (A i).IsHermitian)
    (M : I → QubitChannel) (ψ : State I) :
    (BasisTrace.tensor A * BasisTrace.noisyState M (BasisTrace.pureDensity ψ)).trace =
      (ObservableMean.mean (BasisTrace.law M (spectralBasis h) ψ) (productValue h) : ℂ) := by
  rw [tensor_observable h, BasisTrace.trace_eq_law_mean]

end
end Paper.WalshProduct
