import Paper.ArxivAssignment
import Paper.ArxivCounting
import Paper.ArxivSigned
import Paper.ArxivPattern
import Paper.ReviewWholePhysical

/-!
# SM S3, joint defects under the physical circuit law

The prescribed set is arbitrary. A pattern is charged once and only after
its signed Walsh terms have been collected. Every assigned rectangle uses
the same cyclic schedule, measured register and output bases. The mark
depends on the union of supports while the chosen copy can vary by center.
-/

set_option autoImplicit false
namespace Paper.ArxivJoint
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CircuitDisintegration Paper.CycleCircuit
open Paper.ReviewWhole.Variable (Width)
open Paper.RouteRectangles (Lcost Lcost_eq L1 L1_eq bitSum bit_normalization largest)
open Paper.ShellCut (flipMeasure table table_flipLaw)
open scoped Classical
noncomputable section

variable {L d K : ℕ} {σ : ℕ → Fin 4} {M : Finset (Site L)}
variable {T W U A B : Labels}

/-- SM 1219–1234, including a possibly empty side of the assignment. -/
theorem assigned_pattern (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hn : 1 ≤ ReviewSlide.count L d K) (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (hsep : separated 5 T)
    (hU : ∀ v ∈ T, nhbdCells (ReviewSlide.count L d K) K v ⊆ U)
    (ht : T ⊆ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K A B) :
    Lcost σ d R M i j (fun p => if mask d K U p = (A,B) then 1 else 0) ≤
      8 * 2^U.card * exp (-(1/46080:ℝ)*d*T.card/2) := by
  let X := T.filter (Admits L d K A)
  let Y := T.filter fun v => ¬ Admits L d K A v
  have hx : X ⊆ T := filter_subset _ _
  have hy : Y ⊆ T := filter_subset _ _
  have hcard : X.card + Y.card = T.card := filter_card_add_filter_neg_card_eq_card _
  have hx' : ∀ v ∈ X, Admits L d K A v := fun _ h => (mem_filter.mp h).2
  have hy' : ∀ v ∈ Y, Admits L d K B v := fun _ h =>
    (admits_either H.deep H.many (ht (hy h))).resolve_left (mem_filter.mp h).2
  have h₁ := assigned hσ H.deep H.positive H.small hn M R
    (fun v hv w hw => hsep v (hx hv) w (hx hw)) (fun v hv => hU v (hx hv)) hx'
  have h₂ := assigned hσ H.deep H.positive H.small hn M R
    (fun v hv w hw => hsep v (hy hv) w (hy hw)) (fun v hv => hU v (hy hv)) hy'
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  have hb : 0 ≤ L1 σ d R M (ArxivPattern.indicator d K U B) := by
    rw [(L1_eq hσ hL hd R _).2]
    exact integral_nonneg fun _ => abs_nonneg _
  exact (ArxivPattern.joint_pattern hσ hL hd R hij K U A B).trans (combine hb h₁ h₂ hcard)

/-- SM 1235–1249, the estimate before absorbing the entropy of the masks.
A prescription containing a point outside the grid is allowed. In that
case the set of admissible patterns is empty. -/
theorem series (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hn : 1 ≤ ReviewSlide.count L d K) (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (W : Labels) :
    let V := region (ReviewSlide.count L d K) K W
    Lcost σ d R M i j (prescribed d K W) ≤
        4^V.card * (8 * 2^V.card * exp (-(1/46080:ℝ)*d*W.card/50)) ∧
      4^V.card * (8 * 2^V.card * exp (-(1/46080:ℝ)*d*W.card/50)) ≤
        8 * exp ((9*(K:ℝ)^2*log 8 - (1/46080:ℝ)*d/50)*W.card) := by
  intro V
  let n := ReviewSlide.count L d K
  obtain ⟨c,_,_,hT,hsep,hsize⟩ := largest W
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  refine ⟨(sum_patterns hσ hL hd R i j K W).trans ?_, count_cost d (region_card n K W)⟩
  let C := 8 * 2^V.card * exp (-(1/46080:ℝ)*d*W.card/50)
  refine le_trans (b := ∑ _t ∈ patterns n K W V, C) (sum_le_sum ?_) ?_
  · intro t ht
    have hp := hT.trans (mem_filter.mp ht).2
    exact (assigned_pattern hσ H hn R hij hsep (fun v hv => neighborhood_sub n K (hT hv))
      hp).trans (thin d V.card hsize)
  · rw [sum_const,nsmul_eq_mul]
    have hc : 0 ≤ C := by unfold C; positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast patterns_card n K W V) hc

/-- The physical joint estimate at the stated entropy budget. -/
theorem physical_joint (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (hn : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels) :
    Lcost σ d R M i j (prescribed d K W) ≤ 8 * (q d)^W.card := by
  obtain ⟨h₁,h₂⟩ := series hσ H hn R hij W
  exact h₁.trans (h₂.trans (absorb he _))

/-- Methods, Eq. defect-cost. Fixing the two endpoints divides the cost
by four, hence the determinant in probability units has prefactor two. -/
theorem physical_bits (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (hn : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels) :
    (∫ S, bitSum σ d R M i j (prescribed d K W) S
      ∂SpecialUnitary.productHaar (Index σ L d)) ≤ 2 * (q d)^W.card := by
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  rw [(bit_normalization hσ hL hd R hij _).2]
  linarith only [physical_joint hσ H he hn R hij W]

/-- The exact same mask and rate enter the signed separation estimate. -/
theorem joint (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (hn : 1 ≤ ReviewSlide.count L d K)
    {i j : ↥M} (hij : i ≠ j) :
    Joint (flipMeasure σ L d M) (table σ L d M) i j
      (grid (ReviewSlide.count L d K)) (ArxivPlanar.marks d K) (q d) := by
  refine ⟨ArxivPlanar.marks_sub d K,cost_integrable (table_flipLaw σ L d M).bounded i j,?_⟩
  intro W _
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  have h := physical_joint hσ H he hn (fun _ => 1) hij W
  have hw : (prescribed d K W : SupportPair ↥M → ℝ) =
      WalshCost.unionWeight (fun S => mark W (ArxivPlanar.marks d K S)) :=
    funext (prescribed_mark d K W)
  rw [hw,(Lcost_eq hσ hL hd _ i j _).2,WalshCost.cost_union] at h
  exact h

end
end Paper.ArxivJoint
