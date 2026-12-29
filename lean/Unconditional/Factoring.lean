import Unconditional.SwapFlow
import FinalLayer.PartEdge

/-! Independent swap laws on disjoint regions, for arbitrary interleavings
of gates within the regions. Factorization is deduced from the tag map. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}
    (tag : V → Fin r) (U : Finset V) (e : ℕ → Option (V × V))

def optPartKernel (o : Option (V × V)) (i : Fin r) (S T : Piece tag i) : ℝ :=
  match o with
  | none => if S = T then 1 else 0
  | some a => partKernel tag a i S T

def localWeight : ℕ → ∀ i, Piece tag i → ℝ
  | 0 => partSeed tag U
  | k+1 => fun i T => ∑ S, localWeight k i S * optPartKernel tag (e k) i S T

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
    cases e t with
    | none => dsimp only [optPartKernel]; split_ifs <;> norm_num
    | some a => dsimp only [optPartKernel,partKernel,labelWeight,moveSwap]; split_ifs <;> norm_num

theorem interleaved (t : ℕ) (inside : ∀ j < t, ∀ p, e j = some p → tag p.1 = tag p.2)
    (T : Finset V) :
    swapFlow U e t T = ∏ i, localWeight tag U e t i (sectionOf tag T i) := by
  induction t generalizing T with
  | zero => exact split_seed tag U T
  | succ t ih =>
    simp only [swapFlow,localWeight]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (splitEquiv tag) _ _ ?_
    intro S
    rw [ih (fun j hj => inside j (by omega))]
    cases he : e t with
    | none =>
      have hδ : optLabelWeight none S T =
          ∏ i, optPartKernel tag none i (sectionOf tag S i) (sectionOf tag T i) := by
        simpa only [optLabelWeight,optPartKernel,Subtype.val_inj] using label_delta tag S T
      rw [hδ,← prod_mul_distrib]
      rfl
    | some a =>
      rw [optLabelWeight,split_kernel tag a S T (inside t (by omega) a he),← prod_mul_distrib]
      rfl

theorem independent_flow (t : ℕ) (inside : ∀ j < t, ∀ p, e j = some p → tag p.1 = tag p.2) :
    FactoredFlow U e t (localWeight tag U e t) (assemble tag) := by
  intro f
  refine Fintype.sum_equiv (splitEquiv tag) _ _ ?_
  intro S
  change swapFlow U e t S * f S =
    (∏ i, localWeight tag U e t i (sectionOf tag S i)) * f (assemble tag (sectionOf tag S))
  rw [assemble_sections,interleaved tag U e t inside S]

theorem separated_expansion (E : ℕ → Matching V)
    (t : ℕ) (edges : ∀ j < t, ∃ p, e j = some p ∧ p.1 ≠ p.2 ∧ E j = {p})
    (inside : ∀ j < t, ∀ p, e j = some p → tag p.1 = tag p.2) (q : Word V) :
    evolve E (relaxed U) t q =
      ∑ h : (∀ i, Piece tag i), (∏ i, localWeight tag U e t i (h i)) *
        swapCoeff (assemble tag h) q :=
  expansion_from_flow U E e t edges _ _ (independent_flow tag U e t inside) q

end
end FinalLayer.Repaired
