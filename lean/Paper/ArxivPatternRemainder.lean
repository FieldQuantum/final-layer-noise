import Paper.ArxivPatternBase
import Paper.ReviewSlideCyclicLocal

/-!
# SM S3, a single copy of the defect estimate (lines 1218–1234)

Apply the separated rectangle projection once. The other tests then run on
exactly the complement of the rectangle cells inside U. This yields the
slightly stronger factor 2^|remainder| before replacing it by 2^|U|.
-/

set_option autoImplicit false
namespace Paper.ArxivPattern
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.LightCone
open Paper.RouteRectangles Paper.ReviewSlide
open Paper.CycleCircuit.Local (threshold)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ} {M : Finset (Site L)}

def remainder (U : Labels) (B : Fin r → Box L d K) : Labels :=
  U \ univ.biUnion (fun i => (B i).cells)

/-- The full pattern is equivalent to the rectangle conditions and the
conditions on *all* remaining cells, with no tests outside U. -/
theorem split_tests (P : Plan L d K r) {U A : Labels} (hA : A ⊆ U)
    (hsub : ∀ i, (P.box i).cells ⊆ U)
    (hocc : ∀ i, (P.box i).occupied = A ∩ (P.box i).cells) (S : Finset ↥M) :
    cells d K U S = A ↔ (∀ i, P.accepts M S i) ∧
      ∀ c ∈ remainder U P.box, (∃ x ∈ S, siteCell L d K x.val = c) ↔ c ∈ A := by
  rw [cells_eq_iff hA]
  constructor
  · intro h
    refine ⟨?_, fun c hc => h c (mem_sdiff.mp hc).1⟩
    intro i c hc
    rw [hocc i, mem_inter, and_iff_left hc]
    exact h c (hsub i hc)
  · rintro ⟨hin, hout⟩ c hc
    by_cases h : c ∈ univ.biUnion (fun i => (P.box i).cells)
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      simpa only [hocc i, mem_inter, and_iff_left hi] using hin i c hi
    · exact hout c (mem_sdiff.mpr ⟨hc, h⟩)

/-- Coefficient-wise equality, so no commutation or independence assumption
between the remaining tests and the rectangle projection is needed. -/
theorem split_projection (P : Plan L d K r) {U A : Labels} (hA : A ⊆ U)
    (hsub : ∀ i, (P.box i).cells ⊆ U)
    (hocc : ∀ i, (P.box i).occupied = A ∩ (P.box i).cells)
    {Ω : Type*} (m : Ω → Finset ↥M → ℝ) :
    scaleCoeff m (indicator d K U A) =
      cellTests (scaleCoeff m (P.selector M))
        (cellTestList L d K M (remainder U P.box) A) := by
  funext u S
  rw [ReviewSlide.cellTests_eval_iff]
  simp only [scaleCoeff, indicator, split_tests P hA hsub hocc, P.selector_eq]
  by_cases h : ∀ i, P.accepts M S i <;> simp [h, mul_ite]

/-- The known rectangle estimate is used after taking the actual Haar
average. The extra projection costs at most two per unassigned cell. -/
theorem remainder_bound (T : ReviewSlideCyclic.Setup σ L d K r)
    (M : Finset (Site L)) (R : Site L → Gate Qubit) (U A : Labels)
    (hsub : ∀ i, (T.plan.box i).cells ⊆ U)
    (hocc : ∀ i, (T.plan.box i).occupied = A ∩ (T.plan.box i).cells) :
    L1 σ d R M (indicator d K U A) ≤
      2^(remainder U T.plan.box).card * T.projectedNorm M := by
  have hd := T.plan.regime.hd
  have hL : 2 ≤ L := by
    have hn := T.plan.regime.hN
    have hk := T.plan.regime.hK
    unfold ReviewSlide.count at hn
    rw [Nat.le_div_iff_mul_le (by positivity)] at hn
    exact le_trans (by nlinarith : 2 ≤ 1 * (20*d*K)) hn
  rw [(L1_eq T.cyclic hL (by omega : 4 ≤ d) R _).2]
  by_cases hA : A ⊆ U
  · rw [split_projection T.plan hA hsub hocc]
    have h := (cell_bound (flip_scaled (ShellCut.table_flipLaw σ L d M)
      (T.plan.selector M)) (cellTestList L d K M (remainder U T.plan.box) A)).2
    rw [ReviewSlide.cellTestList_length] at h
    exact h
  · have hn (S : Finset ↥M) : cells d K U S ≠ A :=
      fun he => hA (he ▸ cells_subset d K U S)
    simp only [avgNorm, series, scaleCoeff, indicator, if_neg (hn _), mul_zero, sum_const_zero,
      abs_zero, MeasureTheory.integral_zero]
    exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)

/-- One-copy bound in the manuscript. The family may be empty. In that case
the selector is constant one and the product is one. -/
theorem one_copy (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hK : 1 ≤ K) (hs : 9*K^2 ≤ d) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (R : Site L → Gate Qubit) (U A : Labels)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (hsub : ∀ i, (B i).cells ⊆ U)
    (hocc : ∀ i, (B i).occupied = A ∩ (B i).cells) :
    L1 σ d R M (indicator d K U A) ≤ 2^U.card * ∏ i, boxCost (B i) := by
  let T : ReviewSlideCyclic.Setup σ L d K r :=
    ⟨⟨regime hd hK hs hN, B, hsep⟩, hσ⟩
  refine (remainder_bound T M R U A hsub hocc).trans ?_
  have hc : (remainder U B).card ≤ U.card := card_le_card sdiff_subset
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc)
    (T.product_le hd M) (MeasureTheory.integral_nonneg fun _ => abs_nonneg _) (by positivity)

end
end Paper.ArxivPattern
