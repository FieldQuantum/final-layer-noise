import Paper.RouteSwapTensorOperators
import Paper.RouteSwapTensorCoefficients

/-!
# Tensor comparison against one joint input density

The squared expectation is that of the full tensor product in a single
positive matrix. Only the history weights and Pauli coefficients factor.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset Matrix FinalLayer Paper.ShellCut Paper.ReviewSlide.Words
open scoped Classical Kronecker ComplexOrder Matrix.L2OpNorm
noncomputable section

variable {r : ℕ} {V : Type} [Fintype V] [DecidableEq V] (tag : V → Fin r)
  {B E : Type} {I : Fin r → Type} [DecidableEq E] [∀ i, DecidableEq (I i)]
  [DecidableEq B] [Fintype B] (β : B ≃ (∀ i, I i) × E)
  {ρ : Mat (Register V B)} (z : ∀ i, I i → ℝ)

theorem trace_real (hρ : ρ.PosSemidef) (q : ∀ i, Part tag i) :
    (ρ * tensorPauli tag β q z).trace = ((ρ * tensorPauli tag β q z).trace.re : ℂ) := by
  rw [tensorPauli_eq]
  exact signed_trace_real hρ _ _

theorem trace_expansion (hρ : ρ.PosSemidef) (H : ∀ i, Piece tag i) :
    ((ρ ⊗ₖ ρ) * tensorSwap tag β H z).trace =
      ((∑ q : ∀ i, Part tag i, (∏ i, swapCoeff (H i).val (q i).val) *
        (ρ * tensorPauli tag β q z).trace.re ^ 2 : ℝ) : ℂ) := by
  rw [← tensor_expansion,Matrix.mul_sum,trace_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_smul,← Matrix.mul_kronecker_mul,trace_smul,trace_kronecker,
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,← trace_real tag β z hρ q,sq]

theorem trace_comparison (hρ : ρ.PosSemidef) (U : Finset V) (e : ℕ → V × V)
    (c : ∀ i, Part tag i → ℝ) (hc : ∀ i p, 0 ≤ c i p ∧ c i p ≤ free tag U i p)
    (t : ℕ) (proper : ∀ k < t, (e k).1 ≠ (e k).2)
    (inside : ∀ k < t, tag (e k).1 = tag (e k).2) :
    let b := coeff tag c e t
    (∑ q : ∀ i, Part tag i, (∏ i, b i (q i)) * (ρ * tensorPauli tag β q z).trace.re ^ 2) ≤
    ∑ H ∈ goodChoices (retained tag b), (∏ i, localWeight tag U e t i (H i)) *
      ((ρ ⊗ₖ ρ) * tensorSwap tag β H z).trace.re := by
  intro b
  refine (sum_le_sum (s := univ) fun q _ => mul_le_mul_of_nonneg_right
    (product_comparison tag U e c hc t proper inside q).2 (sq_nonneg _)).trans ?_
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun H _ => ?_)
  rw [← Finset.mul_sum,trace_expansion tag β z hρ H,Complex.ofReal_re]

variable [Nonempty B]

theorem trace_bound (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hz : ∀ i b, |z i b| = 1) (H : ∀ i, Piece tag i) :
    ((ρ ⊗ₖ ρ) * tensorSwap tag β H z).trace.re ≤ 1 := by
  have ht' : (ρ ⊗ₖ ρ).trace = 1 := by rw [trace_kronecker,ht,one_mul]
  exact (Complex.re_le_norm _).trans ((density_trace_bound (density_pair hρ) ht' _).trans_eq
    (tensorSwap_norm tag β H hz))

/-- Bound for a fixed tuple of idle signs and any entangled input density. -/
theorem mixed_input (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hz : ∀ i b, |z i b| = 1)
    (U : Finset V) (e : ℕ → V × V)
    (c : ∀ i, Part tag i → ℝ) (hc : ∀ i p, 0 ≤ c i p ∧ c i p ≤ free tag U i p)
    (t : ℕ) (proper : ∀ k < t, (e k).1 ≠ (e k).2)
    (inside : ∀ k < t, tag (e k).1 = tag (e k).2) :
    let b := coeff tag c e t
    (∑ q : ∀ i, Part tag i, (∏ i, b i (q i)) * (ρ * tensorPauli tag β q z).trace.re ^ 2) ≤
    ∏ i, ∑ H ∈ retained tag b i, localWeight tag U e t i H := by
  intro b
  refine (trace_comparison tag β z hρ U e c hc t proper inside).trans ?_
  rw [← choices_product]
  exact sum_le_sum fun H _ => mul_le_of_le_one_right
    (prod_nonneg fun _ _ => local_nonneg _ _ _ _ _ _) (trace_bound tag β z hρ ht hz H)

end
end Paper.RouteSwapTensor
