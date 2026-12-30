import Paper.RouteSwapTensorMoment
import Paper.RouteSwapTensorRetained

/-!
# S11 rectangular tensor comparison on the actual conditional input

All idle choices use the same joint density matrix. The bound first
retains the exact mass in each rectangle, then uses the larger geometric
test and the separate count of at most two choices per idle qubit.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.ShellCut
open Paper.DepthGeometry Paper.ReviewSlide.Words
open scoped Classical ComplexOrder
noncomputable section

variable {L d ℓ r : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop) (h : Nonempty (F.cut σ hw).Wire)
  {ρ : Mat (Register (F.cut σ hw).Wire (F.cut σ hw).Aux)}

def patternMoment (ρ : Mat (Register (F.cut σ hw).Wire (F.cut σ hw).Aux))
    (a : (F.cut σ hw).Pattern M) : ℝ :=
  ∑ q : ∀ i, Part (F.tag σ hw) i, (∏ i, boxCoeff F σ hw M allow a h i (q i)) *
    (ρ * tensorPauli (F.tag σ hw) (boxes (F.cut σ hw) M (idleTag F σ hw M)) q
      (boxSign (F.cut σ hw) M (idleTag F σ hw M) a)).trace.re ^ 2

/-- Regroup the words and idle signs by rectangle, without factoring the square. -/
theorem word_pattern_eq (a : (F.cut σ hw).Pattern M) :
    (∑ q, (F.cut σ hw).inputCoeff M (F.Accept allow) h a q *
      (ρ * jointPauli q ((F.cut σ hw).sign M a)).trace.re ^ 2) =
      patternMoment F σ hw M allow h ρ a := by
  symm
  refine Fintype.sum_equiv (equivalence (F.tag σ hw)).symm _ _ fun q => ?_
  rw [← input_product F σ hw M allow a h q,tensorPauli_eq,physical_sign]
  rfl

theorem pairedCost_eq :
    (F.cut σ hw).pairedCost M (F.Accept allow) h ρ =
      ∑ a, patternMoment F σ hw M allow h ρ a := by
  exact sum_congr rfl fun a _ => word_pattern_eq F σ hw M allow h a

/-- The fixed-pattern estimate is a product of *retained* local history
masses, before enlarging to the geometric test. -/
theorem pattern_bound (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (a : (F.cut σ hw).Pattern M) :
    patternMoment F σ hw M allow h ρ a ≤
      ∏ i, cost F σ hw M allow h i (sectionOf (idleTag F σ hw M) a i) := by
  simp_rw [cost_eq]
  exact mixed_input (F.tag σ hw) (boxes (F.cut σ hw) M (idleTag F σ hw M)) _ hρ ht
    (boxSign_abs (F.cut σ hw) M (idleTag F σ hw M) a) _ _ _
    (boxSeed_bounds F σ hw M allow a) _ ((F.cut σ hw).edge_proper h) (F.edge_inside σ hw h)

/-- Sum over the idle patterns of each individual rectangle. The density
can be entangled across all active, idle and spectator registers. -/
theorem joint_input (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (F.cut σ hw).pairedCost M (F.Accept allow) h ρ ≤
      ∏ i, ∑ D, cost F σ hw M allow h i D := by
  rw [pairedCost_eq,← sum_patterns]
  exact sum_le_sum fun a _ => pattern_bound F σ hw M allow h hρ ht a

theorem product_bound (hσ : Cyclic σ) :
    (∏ i, ∑ D, cost F σ hw M allow h i D) ≤
      ∏ i, ((2 : ℝ) ^ (F.J σ i).card * mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i)) :=
  prod_le_prod (fun i _ => sum_nonneg fun D _ => cost_nonneg F σ hw M allow h i D)
    (fun i _ => sum_cost_bound F σ hw M allow h hσ i)

/-- The resulting joint entangled-input moment with the printed idle cost. -/
theorem joint_moment (hσ : Cyclic σ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ a, patternMoment F σ hw M allow h ρ a) ≤
      ∏ i, ((2 : ℝ) ^ (F.J σ i).card * mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i)) := by
  rw [← pairedCost_eq]
  exact (joint_input F σ hw M allow h hρ ht).trans (product_bound F σ hw M allow h hσ)

/-- The physical first moment passes through the product of the exact
restricted masses. The geometric enlargement is only the last inequality. -/
theorem physical_comparison (hσ : Cyclic σ) (hs : ∀ i X, allow i X → X ⊆ F.A i) :
    (avgNorm (flipMeasure σ L d M)
      (scaleCoeff (table σ L d M) (fun S => if F.Accept allow S then 1 else 0))) ^ 2 ≤
      (∏ i, ∑ D, cost F σ hw M allow h i D) ∧
    (∏ i, ∑ D, cost F σ hw M allow h i D) ≤
      ∏ i, ((2 : ℝ) ^ (F.J σ i).card * mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i)) := by
  rw [← F.selector_eq σ hw M allow hs]
  obtain ⟨hl,hr⟩ := (F.cut σ hw).density_sup M (F.Accept allow) h
  exact ⟨(hl.trans hr).trans_eq (cutMass_eq F σ hw M allow h),product_bound F σ hw M allow h hσ⟩

end
end Paper.RouteSwapTensor
