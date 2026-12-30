import Paper.CycleCircuitExposedBox

/-!
# Simultaneous prescribed patterns at separated exposed sides

The bound below is on one projected density under one circuit law.
No product assumption about the input to the terminal rectangles is used.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


def pattern (d : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  S.image fun x => cellOf L d x.1

def tupleTest (d : ℕ) {M : Finset (Site L)} (W : Labels) (U : Point → Point)
    (f : Point → Record) (S : Finset ↥M) :=
  ∀ v ∈ W, fits (N_of_Ld L d) (K_of_d d) v (U v) (f v) (pattern d S)

theorem fits_iff {A : Labels} {ξ : Record} (hξ : ξ ∈ records N K v u) :
    fits N K v u ξ A ↔ ∀ p ∈ tiles N K v u ξ.1, p ∈ A ↔ p ∈ ξ.2 := by
  constructor
  · intro h p hp
    change A ∩ tiles N K v u ξ.1 = ξ.2 at h
    rw [← h,mem_inter]
    exact ⟨fun ha => ⟨ha,hp⟩,And.left⟩
  · intro h
    unfold fits occ
    ext p
    rw [mem_inter]
    exact ⟨fun ⟨ha,hp⟩ => (h p hp).mp ha,
      fun hx => let hp := (mem_records.mp hξ).2.2.1 hx
                ⟨(h p hp).mpr hx,hp⟩⟩

theorem tuple_bound (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point) (f : Point → Record)
    (hw : W ⊆ grid (N_of_Ld L d)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v))
    (hf : ∀ v ∈ W, f v ∈ records (N_of_Ld L d) (K_of_d d) v (U v)) :
    avgNorm (circuitFlipMeasure L d M)
      (ShellJoint.pick (circuitSignedWalsh L d M) (tupleTest d W U f)) ≤
        exp (-(d:ℝ)/50000)^W.card := by
  let e : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let B : Fin W.card → Box L d := fun i =>
    box hd (hw (e i).2) (hu _ (e i).2) (hs _ (e i).2) (hf _ (e i).2)
  have hB : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y := by
    intro i j hij x hx y hy
    have he : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    exact physical_gap (le_trans (by decide) (depth_large hd)) hN x y
      (tiles_gap (cell_eight hd) (hw (e i).2) (hw (e j).2) (hs _ (e i).2) (hs _ (e j).2)
        (hsep _ (e i).2 _ (e j).2 he)
        (mem_records.mp (hf _ (e i).2)).2.1 (mem_records.mp (hf _ (e j).2)).2.1
        (box_cell hd _ _ _ (hf _ (e i).2) hN hx) (box_cell hd _ _ _ (hf _ (e j).2) hN hy))

  let P : Plan L d W.card := ⟨regime hd hN,B,hB⟩
  have ht (S : Finset ↥M) (i : Fin W.card) :
      P.accepts M S i ↔ fits (N_of_Ld L d) (K_of_d d) (e i).1
        (U (e i).1) (f (e i).1) (pattern d S) := by
    rw [fits_iff (hf _ (e i).2)]
    simp only [pattern,mem_image]
    rfl
  have hsel : ShellJoint.pick (circuitSignedWalsh L d M) (tupleTest d W U f) =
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
  refine (P.product_le hd M).trans ?_
  have hc (i : Fin W.card) (_ : i ∈ univ) : boxCost (P.box i) ≤ exp (-(d:ℝ)/50000) :=
    box_cost hd (hw (e i).2) (hu _ (e i).2) (hs _ (e i).2) (hf _ (e i).2)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (fun i _ => (exp_pos _).le) hc

end
end Paper.CycleCircuit.Exposed
