import Unconditional.Rectangles
import FinalLayer.PauliComparison
import Unconditional.Schedules

/-! From initial occupied supports to the projected moment. Swap choices
factor by rectangle. Pauli expectations on the common input do not
have to factor. The comparison uses the actual positive twirl kernel. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section


variable {r : ℕ} {H : Fin r → Type} [∀ i, Fintype (H i)]

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The only expansion equality required concerns the relaxed initial
coefficients. No bound on their total Pauli mass is used. -/
theorem projected_from_layers {D : Type} [Fintype D] {loss : ℝ}
    (E : ℕ → Matching V) (t : ℕ) (c : D → Word V → ℝ) (b : Word V → ℝ)
    (evalPauli : D → Word V → ℝ) (w : ∀ i, H i → ℝ)
    (sites : (∀ i, H i) → Finset V) (marks : Fin r → Set (Set V))
    (allowed : ∀ i, Finset (H i)) (hc : ∀ d p, 0 ≤ c d p)
    (hb : ∀ d p, c d p ≤ b p) (hw : ∀ i h, 0 ≤ w i h)
    (occupied : ∀ d p, 0 < c d p → ∀ i, ∀ A ∈ marks i, ∃ x ∈ A, p x ≠ 0)
    (mark : ∀ h i, (∀ A ∈ marks i, ∃ x ∈ cone E A t, x ∈ sites h) → h i ∈ allowed i)
    (expand : ∀ q, evolve E b t q =
      ∑ h : (∀ i, H i), (∏ i, w i (h i)) * swapCoeff (sites h) q)
    (swap : ∀ d h, ∑ q, swapCoeff (sites h) q * (evalPauli d q)^2 ≤ 1)
    (idle : Fin r → ℕ) (count : (Fintype.card D : ℝ) ≤ ∏ i, (2:ℝ)^(idle i))
    (M : Fin r → ℝ) (data : ∀ i, RectangleData (M i) loss)
    (mass : ∀ i, (2:ℝ)^(idle i) * (∑ h ∈ allowed i, w i h) ≤ M i) :
    ProjectedMoment r loss
      (∑ d, ∑ q, evolve E (c d) t q * (evalPauli d q)^2) := by
  classical
  have hm (i : Fin r) : 0 ≤ ∑ h ∈ allowed i, w i h :=
    sum_nonneg fun h _ => hw i h
  refine ProjectedMoment.expansion (fun d => evolve E (c d) t)
    (fun d q => (evalPauli d q)^2) (fun h => ∏ i, w i (h i))
    (fun h => swapCoeff (sites h)) (goodChoices allowed)
    (fun d => evolve_nonneg E (hc d) t) (fun _ _ => sq_nonneg _)
    (fun h => prod_nonneg (fun i _ => hw _ _)) ?_ ?_ ?_ (fun d h _ => swap d h)
    M (fun i => (mul_nonneg (by positivity) (hm i)).trans (mass i)) data ?_
  · intro h q
    dsimp only [swapCoeff]
    split <;> positivity
  · intro d q
    exact (evolve_mono E (hb d) t q).trans (expand q).le
  · intro d q hq h hs
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i => mark h i ?_⟩
    intro A hA
    exact hit_from_coeff E (c d) A (fun p hp => occupied d p hp i A hA) t q hq (sites h) hs
  · rw [choices_product]
    apply (mul_le_mul_of_nonneg_right count (prod_nonneg (fun i _ => hm i))).trans
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => mul_nonneg (by positivity) (hm i)) (fun i _ => mass i)

end
end FinalLayer.Repaired
