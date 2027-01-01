import Paper.RouteSwapTensorOperators

/-!
# Operator products at the idle outputs of a rectangle in S11

The diagonal sign acts on the idle coordinates and extends by identity
on the active wires. The unsigned swap leaves both idle coordinates fixed.
These identities express the local factors of the rectangular tensor as
ordinary matrix products with one or two copies of the idle observable.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset Matrix FinalLayer Paper.ShellCut Paper.ReviewSlide.Words
open scoped Classical Kronecker Matrix.L2OpNorm
noncomputable section

section Local

variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

def signOperator (W : Type) [Fintype W] (z : B → ℝ) : Mat (Register W B) :=
  diagonal fun x => (z x.2 : ℂ)

theorem pauli_factor (p : Word W) (z : B → ℝ) :
    jointPauli p z = jointPauli p (fun _ : B => 1) * signOperator W z := by
  ext x y
  by_cases h : y.2 = x.2 <;> simp [signOperator, jointPauli, mul_diagonal, h]

theorem swap_factor (H : Finset W) (z : B → ℝ) :
    jointSwap H z = jointSwap H (fun _ : B => 1) *
      (signOperator W z ⊗ₖ signOperator W z) := by
  ext u v
  simp only [signOperator, diagonal_kronecker_diagonal, mul_diagonal, jointSwap, of_apply]
  by_cases h : v = jointExchange H u
  · subst v
    simp [jointExchange]
  simp [h]

theorem local_swap_norm [Nonempty B] (H : Finset W) {z : B → ℝ}
    (hz : ∀ b, |z b| = 1) :
    ‖jointSwap H (fun _ : B => 1) * (signOperator W z ⊗ₖ signOperator W z)‖ = 1 := by
  rw [← swap_factor]
  exact jointSwap_norm H hz

end Local

variable {r : ℕ} {V : Type} [Fintype V] (tag : V → Fin r) {B E : Type}
  {I : Fin r → Type} (β : B ≃ (∀ i, I i) × E) [DecidableEq E]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem tensorPauli_factors (q : ∀ i, Part tag i) (z : ∀ i, I i → ℝ) :
    tensorPauli tag β q z = of fun u v => if (β v.2).2 = (β u.2).2 then
      ∏ i, (jointPauli (boxWord tag i (q i)) (fun _ : I i => 1) *
        signOperator ↥(region tag i) (z i)) (slot tag β i u) (slot tag β i v)
      else 0 := by
  simp_rw [← pauli_factor]
  rfl

theorem tensorSwap_factors [DecidableEq V] (H : ∀ i, Piece tag i) (z : ∀ i, I i → ℝ) :
    tensorSwap tag β H z = of fun u v => if spectator β v = spectator β u then
      ∏ i, (jointSwap (boxLabel tag i (H i)) (fun _ : I i => 1) *
        (signOperator ↥(region tag i) (z i) ⊗ₖ signOperator ↥(region tag i) (z i)))
        (pairSlot tag β i u) (pairSlot tag β i v)
      else 0 := by
  simp_rw [← swap_factor]
  rfl

end
end Paper.RouteSwapTensor
