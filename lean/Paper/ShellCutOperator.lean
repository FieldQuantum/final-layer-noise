import Paper.ShellCutCoefficient
import Paper.WalshProduct
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The signed swap operator on a common cut register

The auxiliary register includes all untouched sites. A diagonal sign
may depend jointly on these sites. Swapping active wires never moves
the auxiliary entries, so the resulting operator is a Hermitian
involution on two copies of the full register.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset Matrix FinalLayer
open scoped Matrix.L2OpNorm Kronecker
noncomputable section

variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

abbrev Register (W B : Type) := Config W × B

def jointPauli (p : Word W) (z : B → ℝ) : Mat (Register W B) :=
  of fun x y => if y.2 = x.2 then stringEntry p x.1 y.1 * (z x.2 : ℂ) else 0

def jointExchange (H : Finset W) (u : Register W B × Register W B) :
    Register W B × Register W B :=
  ((patched H u.1.1 u.2.1, u.1.2), (patched H u.2.1 u.1.1, u.2.2))

def jointSwap (H : Finset W) (z : B → ℝ) : Mat (Register W B × Register W B) :=
  of fun u v => if v = jointExchange H u then ((z u.1.2 * z u.2.2 : ℝ) : ℂ) else 0

omit [Fintype B] [DecidableEq B] [Fintype W] in
theorem jointExchange_inv (H : Finset W) :
    Function.Involutive (jointExchange (B := B) H) := by
  rintro ⟨⟨a,x⟩,⟨b,y⟩⟩
  have h (a b : Config W) : patched H (patched H a b) (patched H b a) = a := by
    funext i
    by_cases hi : i ∈ H <;> simp [patched,hi]
  simp [jointExchange,h]

omit [Fintype B] [DecidableEq W] in
theorem jointPauli_hermitian (p : Word W) (z : B → ℝ) : (jointPauli p z).IsHermitian := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases he : x = y
  · subst y
    simp [jointPauli,string_star,star_mul']
  simp [jointPauli,he,Ne.symm he]

omit [Fintype B] in
theorem jointSwap_hermitian (H : Finset W) (z : B → ℝ) : (jointSwap H z).IsHermitian := by
  ext u v
  rw [conjTranspose_apply,jointSwap,of_apply,of_apply]
  by_cases h : v = jointExchange H u
  · subst v
    rw [if_pos rfl,if_pos (jointExchange_inv H u).symm]
    simp [jointExchange]
  · have h' : u ≠ jointExchange H v := fun e =>
      h (e.symm ▸ (jointExchange_inv H v).symm)
    simp [h,h']

theorem jointSwap_sq (H : Finset W) {z : B → ℝ} (hz : ∀ a, |z a| = 1) :
    jointSwap H z * jointSwap H z = 1 := by
  ext u v
  simp only [Matrix.mul_apply,jointSwap,of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true,jointExchange_inv H u,Matrix.one_apply]
  by_cases he : v = u
  · subst v
    have hs (a : B) : z a ^ 2 = 1 := by rw [← sq_abs,hz,one_pow]
    simp only [if_true,jointExchange,← Complex.ofReal_mul]
    rw [← sq,mul_pow,hs,hs]
    norm_num
  simp [he, Ne.symm he]

theorem jointSwap_unitary (H : Finset W) {z : B → ℝ} (hz : ∀ a, |z a| = 1) :
    jointSwap H z ∈ unitary (Mat (Register W B × Register W B)) := by
  rw [unitary.mem_iff, Matrix.star_eq_conjTranspose,(jointSwap_hermitian H z).eq]
  exact ⟨jointSwap_sq H hz,jointSwap_sq H hz⟩

theorem jointSwap_norm [Nonempty B] (H : Finset W) {z : B → ℝ}
    (hz : ∀ a, |z a| = 1) : ‖jointSwap H z‖ = 1 :=
  CStarRing.norm_of_mem_unitary (jointSwap_unitary H hz)

omit [Fintype B] in
theorem jointSwap_expansion (H : Finset W) (z : B → ℝ) :
    (∑ p, (swapCoeff H p : ℂ) • (jointPauli p z ⊗ₖ jointPauli p z)) = jointSwap H z := by
  ext ⟨⟨x,a⟩,⟨u,c⟩⟩ ⟨⟨y,b⟩,⟨v,d⟩⟩
  simp only [Matrix.sum_apply,smul_apply,smul_eq_mul,kroneckerMap_apply,jointPauli,of_apply,
    jointSwap,jointExchange,Prod.mk.injEq]
  by_cases h₁ : b = a
  · subst b
    by_cases h₂ : d = c
    · subst d
      simp only [if_true,and_true]
      have he (p : Word W) : (swapCoeff H p : ℂ) *
          (stringEntry p x y * (z a : ℂ) * (stringEntry p u v * (z c : ℂ))) =
          (swapCoeff H p : ℂ) * (stringEntry p x y * stringEntry p u v) *
            ((z a : ℂ) * (z c : ℂ)) := by ring
      simp_rw [he,← sum_mul,swap_entries]
      simp [exchangeSites,ite_mul]
    simp [h₂]
  simp [h₁]

/-- The Hilbert space operator norm used for two copies. -/
abbrev twoCopyNorm {D : Type} [Fintype D] [DecidableEq D] (A : Mat (D × D)) : ℝ := ‖A‖

namespace Cut

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d) (M : Finset (Paper.Circuit.Site L))

theorem sign_abs (a : C.Pattern M) (b : C.Aux) : |C.sign M a b| = 1 := by
  rw [sign,abs_prod]
  exact prod_eq_one fun v _ => by split <;> norm_num

/-- Regrouping the paired Paulis for a fixed untouched pattern on the
physical cut gives a norm-one operator, even across multiple rectangles. -/
theorem signed_swap_norm (a : C.Pattern M) (H : Finset C.Wire) :
    twoCopyNorm (∑ p, (swapCoeff H p : ℂ) •
      (jointPauli p (C.sign M a) ⊗ₖ jointPauli p (C.sign M a))) = 1 := by
  rw [jointSwap_expansion]
  exact jointSwap_norm H (C.sign_abs M a)

end Cut

end
end Paper.ShellCut
