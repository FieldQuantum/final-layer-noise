import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Exact row transfer with unread outcomes

A partial measurement does not coherently sum the amplitudes of the
different unobserved words. The finite identities below show that
keeping those words as separate branches or retaining their common
density matrix gives exactly the same next-row probabilities.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Trace
open Finset ComplexConjugate
noncomputable section

variable {X Y B E : Type} [Fintype X] [Fintype B] [Fintype E]

/-- Each row stores the amplitudes for one previously hidden record. -/
def density (ψ : B → X → ℂ) (x x' : X) : ℂ :=
  ∑ b, conj (ψ b x) * ψ b x'

/-- The type E enumerates compatible completions of the new pair. -/
def applyPair (ψ : B → X → ℂ) (k : E → X → Y → ℂ) (eb : E × B) (y : Y) :=
  ∑ x, ψ eb.2 x * k eb.1 x y

def transfer (ρ : X → X → ℂ) (k : E → X → Y → ℂ) (y y' : Y) :=
  ∑ e, ∑ x, ∑ x', conj (k e x y) * ρ x x' * k e x' y'

/-- The update by a sum of conjugated matrices gives the same density
as appending each new completion to the branch labels. -/
theorem apply_density (ψ : B → X → ℂ) (k : E → X → Y → ℂ) :
    density (applyPair ψ k) = transfer (density ψ) k := by
  funext y y'
  rw [density,Fintype.sum_prod_type,transfer]
  refine sum_congr rfl fun e _ => ?_
  simp only [applyPair,map_sum,map_mul,density]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x' _ => sum_congr rfl fun b _ => by ring

/-- In particular a diagonal entry is the sum of the Born masses of
all old records and new omitted outcomes, with no cross terms. -/
theorem probabilities (ψ : B → X → ℂ) (k : E → X → Y → ℂ) (y : Y) :
    (transfer (density ψ) k y y).re =
      ∑ e, ∑ b, Complex.normSq (∑ x, ψ b x * k e x y) := by
  rw [← apply_density,density,Fintype.sum_prod_type]
  simp only [Complex.re_sum,applyPair]
  exact sum_congr rfl fun e _ => sum_congr rfl fun b _ => by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

variable {Z : Type} [Fintype Y]

omit [Fintype B] [Fintype E] in
/-- An interval of fully observed pairs can be contracted into one
matrix before applying it to every branch. -/
theorem merge (ψ : B → X → ℂ) (k : E → X → Y → ℂ) (g : Y → Z → ℂ)
    (eb : E × B) (z : Z) :
    (∑ y, applyPair ψ k eb y * g y z) =
      applyPair ψ (fun e x t => ∑ y, k e x y * g y t) eb z := by
  simp only [applyPair,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

end
end Paper.ReviewIterate.Trace
