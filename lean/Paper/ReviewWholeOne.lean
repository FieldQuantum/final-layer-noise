import Paper.ReviewWholeBoxes

/-! # SM S3, joint projections at variable width and the separated-side estimate -/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.CycleCircuit.Exposed
open Paper.ReviewSlide (siteCell block block_in_grid siteCell_in_grid Box boxCost)
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}

def pattern (d K : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  S.image fun x => siteCell L d K x.1

def tupleTest (d K : ℕ) {M : Finset (Site L)} (W : Labels) (U : Point → Point)
    (f : Point → Record) (S : Finset ↥M) :=
  ∀ v ∈ W, fits (ReviewSlide.count L d K) (K) v (U v) (f v) (pattern d K S)

theorem tuple_bound (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point) (f : Point → Record)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hf : ∀ v ∈ W, f v ∈ records (ReviewSlide.count L d K) (K) v (U v)) :
    avgNorm (circuitFlipMeasure L d M)
      (ShellJoint.pick (circuitSignedWalsh L d M) (tupleTest d K W U f)) ≤
        exp (-(d:ℝ)/46080)^W.card := by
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
  have ht (S : Finset ↥M) (i : Fin W.card) :
      P.accepts M S i ↔ fits (ReviewSlide.count L d K) (K) (e i).1
        (U (e i).1) (f (e i).1) (pattern d K S) := by
    rw [fits_iff (hf _ (e i).2)]
    simp only [pattern,mem_image]
    rfl
  have hsel : ShellJoint.pick (circuitSignedWalsh L d M) (tupleTest d K W U f) =
      scaleCoeff (circuitSignedWalsh L d M) (P.selector M) := by
    funext z S
    unfold ShellJoint.pick scaleCoeff
    rw [P.selector_eq]
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · exact fun h i => (ht S i).mpr (h _ (e i).2)
    · intro h v hv
      have he := (ht S (e.symm ⟨v,hv⟩)).mp (h _)
      simpa only [e.apply_symm_apply] using he
  rw [hsel]
  refine (P.product_le H.deep M).trans ?_
  have hc (i : Fin W.card) (_ : i ∈ univ) : boxCost (P.box i) ≤ exp (-(d:ℝ)/46080) :=
    box_cost H (hw (e i).2) (hu _ (e i).2) (hs _ (e i).2) (hf _ (e i).2)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (fun i _ => (exp_pos _).le) hc

open ShellJoint (pick projection_triangle)

theorem one_copy (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v)) :
    avgNorm (circuitFlipMeasure L d M)
      (pick (circuitSignedWalsh L d M)
        (fun S => ∀ v ∈ W, selected (K) v (U v) (pattern d K S))) ≤
      exp (-(d:ℝ)/92160)^W.card := by
  let R := fun v => records (ReviewSlide.count L d K) (K) v (U v)
  let w := fun (_ : Point) (_ : Record) => exp (-(d:ℝ)/46080)
  have hcost : (∏ v ∈ W, ∑ ξ ∈ R v, w v ξ) ≤ exp (-(d:ℝ)/92160)^W.card := by
    have hc (v : Point) (hv : v ∈ W) : (∑ ξ ∈ R v, w v ξ) ≤ exp (-(d:ℝ)/92160) := by
      rw [sum_const, nsmul_eq_mul]
      exact H.total_record_cost (hw hv) (hs v hv)
    simpa only [prod_const] using prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) hc
  refine le_trans ?_ hcost
  rw [prod_sum W R w]
  refine (projection_triangle (circuitSignedWalsh_flipLaw L d M) (W.pi R) _
    (fun f => tupleTest d K W U (chosen f)) ?_).trans (sum_le_sum ?_)
  · intro S
    exact selected_proj_all (H.eight) W U hw hu hs (pattern d K S)
  intro f hf
  simpa only [w,prod_const,card_attach] using
    tuple_bound H hN M W U (chosen f) hw hsep hu hs (chosen_mem hf)

end
end Paper.ReviewWhole.Variable
