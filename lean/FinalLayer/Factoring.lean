import FinalLayer.PartEdge

/-! Independent swap laws on disjoint regions, for arbitrary interleavings
of gates within the regions. Factorization is deduced from the tag map. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}
    (tag : V → Fin r) (U : Finset V) (e : ℕ → V × V)

def localWeight : ℕ → ∀ i, Piece tag i → ℝ
  | 0 => partSeed tag U
  | k+1 => fun i T => ∑ S, localWeight k i S * partKernel tag (e k) i S T

theorem local_nonneg (t : ℕ) (i : Fin r) (T : Piece tag i) :
    0 ≤ localWeight tag U e t i T := by
  induction t generalizing T with
  | zero =>
    apply prod_nonneg
    intro x _
    unfold factorSeed
    split_ifs <;> norm_num
  | succ t ih =>
    rw [localWeight]
    apply sum_nonneg
    intro S _
    apply mul_nonneg (ih S)
    dsimp only [partKernel,labelWeight,moveSwap]
    split_ifs <;> norm_num

theorem interleaved (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (T : Finset V) :
    swapFlow U e t T = ∏ i, localWeight tag U e t i (sectionOf tag T i) := by
  induction t generalizing T with
  | zero => exact split_seed tag U T
  | succ t ih =>
    simp only [swapFlow,localWeight]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (splitEquiv tag) _ _ ?_
    intro S
    rw [ih (fun j hj => inside j (by omega)),split_kernel tag (e t) S T (inside t (by omega)),
      ← prod_mul_distrib]
    rfl

theorem independent_flow (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2) :
    FactoredFlow U e t (localWeight tag U e t) (assemble tag) := by
  intro f
  refine Fintype.sum_equiv (splitEquiv tag) _ _ ?_
  intro S
  change swapFlow U e t S * f S =
    (∏ i, localWeight tag U e t i (sectionOf tag S i)) * f (assemble tag (sectionOf tag S))
  rw [assemble_sections,interleaved tag U e t inside S]

theorem separated_expansion (E : ℕ → Matching V)
    (t : ℕ) (edges : ∀ j < t, (e j).1 ≠ (e j).2 ∧ E j = {e j})
    (inside : ∀ j < t, tag (e j).1 = tag (e j).2) (q : Word V) :
    evolve E (relaxed U) t q =
      ∑ h : (∀ i, Piece tag i), (∏ i, localWeight tag U e t i (h i)) *
        swapCoeff (assemble tag h) q :=
  expansion_from_flow U E e t edges _ _ (independent_flow tag U e t inside) q

end
end FinalLayer
