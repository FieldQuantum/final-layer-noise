import Paper.CycleCircuitHole
import Paper.GroupCostCriterion
import Paper.GroupCostReveal

/-!
# From a grouped two-point estimate to the physical reveal bound

The permitted grouping and the matching permutation can be chosen before
the circuit is sampled. Neither is tied to a particular measurement basis.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset Real FinalLayer
open Paper.Circuit Paper.DepthGeometry Paper.GroupOrder
noncomputable section

variable {L d N D : ℕ} {σ : ℕ → Fin 4}

/-- Both conventions for any cyclic schedule with the grouped estimate. -/
theorem special_hole_grouped (hσ : Cyclic σ) (hd : 4 ≤ d)
    {P : GroupOrder.Partition L N D} (hp : GroupCost.PairEstimate σ P d)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (A : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (ha : A ⊆ grid N)
    (hu : unread (blockOf P) (insert i (insert j F)) A) (hs : separate A) :
    let R := blockGap (blockOf P i) (blockOf P j)
    let H := holeFactor N R A.card
    specialCov σ L d W F i j ≤ 144 * H ∧
    specialDelta σ L d W F i j ≤ 72 * H := by
  intro R H
  have hspin : specialCov σ L d W F i j ≤ 144 * H := by
    rw [(specialCov_transfer hσ (size_of_endpoints hij) hd W hj i).2,
      GroupCost.meanResidual_singleton_eq_pairMean hij hi hj]
    let S := insert i (insert j F)
    let a : ↥S := ⟨i,mem_insert_self _ _⟩
    let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    have h := hp S a b R (blockGap_span _ _) A ha ((unread_iff _ _ _).mp hu)
    unfold H holeFactor
    rw [← mul_assoc]
    rcases hs with hs | hs
    · exact h Prod.fst (Or.inl rfl) hs
    · exact h Prod.snd (Or.inr rfl) hs
  exact ⟨hspin, by rw [specialCov_eq_delta] at hspin; linarith⟩

end
end Paper.CycleCircuit
