import Paper.RouteRectanglesTransfer
import Paper.ReviewSlideCoverage

/-!
# SM S3, fixed cell patterns (lines 1183–1217)

A pattern records the occupied cells in a prescribed set only. Both supports
are evaluated on the same measured set, gate realization and exterior signs.
The joint indicator is a product even if the two patterns overlap.
-/

set_option autoImplicit false
namespace Paper.ArxivPattern
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.RouteRectangles
open Paper.CycleCircuit.WalshCost (productWeight)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

/-- Ignore every cell outside the tested region, including occupied ones. -/
def cells (d K : ℕ) (U : Labels) (S : Finset ↥M) : Labels :=
  (S.image fun x => ReviewSlide.siteCell L d K x.val) ∩ U

def indicator (d K : ℕ) (U A : Labels) (S : Finset ↥M) : ℝ :=
  if cells d K U S = A then 1 else 0

theorem cells_subset (d K : ℕ) (U : Labels) (S : Finset ↥M) :
    cells d K U S ⊆ U := inter_subset_right

theorem cells_eq_iff {U A : Labels} (hA : A ⊆ U) (S : Finset ↥M) :
    cells d K U S = A ↔
      ∀ c ∈ U, (∃ x ∈ S, ReviewSlide.siteCell L d K x.val = c) ↔ c ∈ A := by
  constructor
  · intro he c hc
    rw [← he]
    simp [cells, hc]
  · intro h
    ext c
    by_cases hc : c ∈ U
    · simpa [cells, hc] using h c hc
    · simp [cells, hc, show c ∉ A from fun ha => hc (hA ha)]

/-- The coefficient after exactly the prescribed occupied/empty projections. -/
theorem projection {Ω : Type*} (m : Ω → Finset ↥M → ℝ)
    {U A : Labels} (hA : A ⊆ U) :
    cellTests m (ReviewSlide.cellTestList L d K M U A) =
      scaleCoeff m (indicator d K U A) := by
  funext u S
  simp [ReviewSlide.cellTests_eval_iff, scaleCoeff, indicator, cells_eq_iff hA, mul_ite]

theorem joint_eq (d K : ℕ) (U A B : Labels) :
    (fun p : SupportPair ↥M =>
      if (cells d K U p.1, cells d K U p.2) = (A, B) then (1 : ℝ) else 0) =
    productWeight (indicator d K U A) (indicator d K U B) := by
  funext p
  by_cases ha : cells d K U p.1 = A <;> by_cases hb : cells d K U p.2 = B <;>
    simp [productWeight, indicator, ha, hb]

/-- Auxiliary Lemma (cost of a joint pattern), with the physical product law. -/
theorem joint_pattern (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (K : ℕ) (U A B : Labels) :
    Lcost σ d R M i j (fun p =>
      if (cells d K U p.1, cells d K U p.2) = (A, B) then 1 else 0) ≤
      8 * Real.sqrt (L1 σ d R M (indicator d K U A) * L1 σ d R M (indicator d K U B)) := by
  rw [joint_eq]
  exact physical_product hσ hL hd R hij _ _

end
end Paper.ArxivPattern
