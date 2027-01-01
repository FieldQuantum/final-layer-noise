import Paper.ArxivPatternEndpoints
import Paper.ArxivPatternRemainder

/-!
# SM S3, joint pattern estimates on the physical circuit (lines 1183–1234)

* `joint_pattern` gives the factor eight for the signed Walsh determinant.
* `restricted_mass` and `restricted_determinant` identify the actual bit entries.
* `physical_remainder` and `one_copy` give the bounds before and after the
  local suppression estimate, including an empty family of rectangles.
-/

set_option autoImplicit false
namespace Paper.ArxivPattern
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CircuitDisintegration Paper.CycleCircuit
open Paper.RouteRectangles Paper.ReviewSlide Paper.SpecialUnitary
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ} {M : Finset (Site L)}

/-- The physical L1 functional is the average of the absolute restricted
density. Its measured marginal uses precisely the same register as the tests. -/
theorem physical_density (σ : ℕ → Fin 4) (d K : ℕ) (R : Site L → Gate Qubit)
    (M : Finset (Site L)) (U A : Labels) :
    L1 σ d R M (indicator d K U A) =
      ∫ S, (∫ x, |density d K U A (Plan.subLaw M (measurement σ L d R S)) x| ∂unifBool ↥M)
        ∂productHaar (Index σ L d) := by
  rfl

/-- The bit determinant incurs the additional factor 1/4, with both
probabilities taken from one and the same random circuit. -/
theorem joint_pattern_bits (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (K : ℕ) (U A B : Labels) :
    (∫ S, bitSum σ d R M i j (fun q =>
        if (cells d K U q.1, cells d K U q.2) = (A, B) then 1 else 0) S
      ∂productHaar (Index σ L d)) ≤
      2 * Real.sqrt (L1 σ d R M (indicator d K U A) * L1 σ d R M (indicator d K U B)) := by
  rw [(bit_normalization hσ hL hd R hij _).2]
  linarith only [joint_pattern hσ hL hd R hij K U A B]

/-- Before bounding the rectangle family, only the unassigned cells cost a
factor two. All integrals here are over physical special-unitary gates. -/
theorem physical_remainder (T : ReviewSlideCyclic.Setup σ L d K r)
    (M : Finset (Site L)) (R : Site L → Gate Qubit) (U A : Labels)
    (hsub : ∀ i, (T.plan.box i).cells ⊆ U)
    (hocc : ∀ i, (T.plan.box i).occupied = A ∩ (T.plan.box i).cells) :
    L1 σ d R M (indicator d K U A) ≤ 2^(remainder U T.plan.box).card *
      ∫ S, familyL1 T.plan.box M (measurement σ L d R S) ∂productHaar (Index σ L d) := by
  have h := remainder_bound T M R U A hsub hocc
  rw [← (T.physical_projection M R).2] at h
  simpa only [T.plan.projectionL1_eq] using h

/-- With zero assigned rectangles the physical family has norm exactly one.
There may still be unassigned cells, accounted for by the remainder. -/
theorem empty_family (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (B : Fin 0 → Box L d K) (M : Finset (Site L)) (R : Site L → Gate Qubit) :
    (∫ S, familyL1 B M (measurement σ L d R S) ∂productHaar (Index σ L d)) = 1 := by
  rw [← empty_norm hσ hL hd R M]
  simp only [familyL1, IsEmpty.forall_iff, ite_true, L1, WalshCost.lawMean,
    WalshCost.value, mul_one]
  rfl

end
end Paper.ArxivPattern
