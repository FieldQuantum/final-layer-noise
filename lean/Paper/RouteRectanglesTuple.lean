import Paper.ReviewWholeHits
import Paper.ReviewSlideCyclicLocal

/-!
# Cyclic S3 projection onto a tuple of first stopping records

The records and rectangle separation are independent of the clock phase.
The common circuit order enters at the product estimate for this one plan.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (depth_large)
open Paper.CycleCircuit.Exposed (Record records tiles_gap mem_records fits fits_iff
  selected selected_proj_all chosen chosen_mem)
open Paper.ReviewSlide (Box boxCost)
open Paper.ReviewWhole.Variable (Width box physical_gap box_cell box_cost pattern tupleTest
  active region selected_iff_active not_mem_active)
open Paper.ShellCut (table flipMeasure table_flipLaw)
open Paper.ShellJoint (pick projection_triangle pick_contract)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

theorem tuple_plan (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (W : Labels) (U : Point → Point) (f : Point → Record)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hf : ∀ v ∈ W, f v ∈ records (ReviewSlide.count L d K) K v (U v)) :
    ∃ P : ReviewSlide.Plan L d K W.card,
      (∀ (M : Finset (Site L)) (S : Finset ↥M),
        P.selector M S = ShellJoint.flag (tupleTest d K W U f S)) ∧
      (∏ i, boxCost (P.box i)) ≤ exp (-(d:ℝ)/46080)^W.card := by
  let e : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let B : Fin W.card → Box L d K := fun i =>
    box H (hw (e i).2) (hu _ (e i).2) (hs _ (e i).2) (hf _ (e i).2)
  have hB : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y := by
    intro i j hij x hx y hy
    have he : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    exact physical_gap (le_trans (by decide) (depth_large H.deep)) H.positive hN x y
      (tiles_gap (H.eight) (hw (e i).2) (hw (e j).2) (hs _ (e i).2) (hs _ (e j).2)
        (hsep _ (e i).2 _ (e j).2 he)
        (mem_records.mp (hf _ (e i).2)).2.1 (mem_records.mp (hf _ (e j).2)).2.1
        (box_cell H _ _ _ (hf _ (e i).2) hN hx) (box_cell H _ _ _ (hf _ (e j).2) hN hy))

  let P : ReviewSlide.Plan L d K W.card := ⟨ReviewSlide.regime H.deep H.positive H.small hN,B,hB⟩
  have ht (M : Finset (Site L)) (S : Finset ↥M) (i : Fin W.card) :
      P.accepts M S i ↔ fits (ReviewSlide.count L d K) K (e i).1
        (U (e i).1) (f (e i).1) (pattern d K S) := by
    rw [fits_iff (hf _ (e i).2)]
    simp only [pattern,mem_image]
    rfl
  refine ⟨P,?_,?_⟩
  · intro M S
    rw [P.selector_eq,ShellJoint.flag]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h v hv
      have he := (ht M S (e.symm ⟨v,hv⟩)).mp (h _)
      simpa only [e.apply_symm_apply] using he
    · exact fun h i => (ht M S i).mpr (h _ (e i).2)
  have hc (i : Fin W.card) (_ : i ∈ univ) : boxCost (P.box i) ≤ exp (-(d:ℝ)/46080) :=
    box_cost H (hw (e i).2) (hu _ (e i).2) (hs _ (e i).2) (hf _ (e i).2)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (fun i _ => (exp_pos _).le) hc

theorem tuple_bound (hσ : DepthGeometry.Cyclic σ) (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point) (f : Point → Record)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hf : ∀ v ∈ W, f v ∈ records (ReviewSlide.count L d K) K v (U v)) :
    avgNorm (flipMeasure σ L d M)
      (pick (table σ L d M) (tupleTest d K W U f)) ≤
        exp (-(d:ℝ)/46080)^W.card := by
  obtain ⟨P,hsel,hcost⟩ := tuple_plan H hN W U f hw hsep hu hs hf
  let S : ReviewSlideCyclic.Setup σ L d K W.card := ⟨P,hσ⟩
  have he : P.selector M = fun X => ShellJoint.flag (tupleTest d K W U f X) :=
    funext (hsel M)
  have hp := (S.product_le H.deep M).trans hcost
  unfold ReviewSlideCyclic.Setup.projectedNorm at hp
  change avgNorm _ (scaleCoeff _ (P.selector M)) ≤ _ at hp
  rw [he] at hp
  exact hp

theorem one_copy (hσ : DepthGeometry.Cyclic σ) (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v)) :
    avgNorm (flipMeasure σ L d M)
      (pick (table σ L d M)
        (fun S => ∀ v ∈ W, selected K v (U v) (pattern d K S))) ≤
      exp (-(d:ℝ)/92160)^W.card := by
  let R := fun v => records (ReviewSlide.count L d K) K v (U v)
  let w := fun (_ : Point) (_ : Record) => exp (-(d:ℝ)/46080)
  have hcost : (∏ v ∈ W, ∑ ξ ∈ R v, w v ξ) ≤ exp (-(d:ℝ)/92160)^W.card := by
    have hc (v : Point) (hv : v ∈ W) : (∑ ξ ∈ R v, w v ξ) ≤ exp (-(d:ℝ)/92160) := by
      rw [sum_const, nsmul_eq_mul]
      exact H.total_record_cost (hw hv) (hs v hv)
    simpa only [prod_const] using prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) hc
  refine le_trans ?_ hcost
  rw [prod_sum W R w]
  refine (projection_triangle (table_flipLaw σ L d M) (W.pi R) _
    (fun f => tupleTest d K W U (chosen f)) ?_).trans (sum_le_sum ?_)
  · intro S
    exact selected_proj_all (H.eight) W U hw hu hs (pattern d K S)
  intro f hf
  simpa only [w,prod_const,card_attach] using
    tuple_bound hσ H hN M W U (chosen f) hw hsep hu hs (chosen_mem hf)

variable {M : Finset (Site L)}

theorem one_copy_extra (hσ : DepthGeometry.Cyclic σ) (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) :
    avgNorm (flipMeasure σ L d M)
      (pick (table σ L d M) (fun S => W ⊆ active d K S ∧ Disjoint D S)) ≤
      exp (W.card * (-(d:ℝ)/92160)) := by
  rw [exp_nat_mul]
  refine le_trans (pick_contract (table_flipLaw σ L d M) D ?_)
    (one_copy hσ H hN M W U hw hsep hu hs)
  intro S
  simp only [selected_iff_active (le_trans (by decide) (depth_large H.deep)) H.positive hN,
    not_mem_active]
  exact ⟨fun ⟨h,h'⟩ => ⟨fun v hv => ⟨h hv,h'.mono_left (hD v hv)⟩,h'⟩,
    fun ⟨h,h'⟩ => ⟨fun v hv => (h v hv).1,h'⟩⟩

end
end Paper.RouteRectangles
