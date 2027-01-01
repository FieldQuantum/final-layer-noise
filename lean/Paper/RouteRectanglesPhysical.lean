import Paper.RouteRectanglesJoint
import Paper.RouteRectanglesTransfer
import Paper.ReviewWholePhysical

/-!
# Exposed sides and joint defects on the original SU(4) circuit law

These estimates have the same constants for both S3 widths, uniformly
in the cyclic order and the final phase. The displayed one-copy and
two-copy costs are means over the exact measurement probabilities.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid Paper.CycleCircuit
open Paper.CycleCircuit.WalshCost (unionWeight cost_union)
open Paper.ReviewWhole.Variable (Width tupleTest pattern selected_iff_active active defects)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

/-- A fixed tuple is a projection on the actual physical density. -/
theorem physical_tuple (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (R : Site L → Gate Qubit)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point) (f : Point → Exposed.Record)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hf : ∀ v ∈ W, f v ∈ Exposed.records (ReviewSlide.count L d K) K v (U v)) :
    L1 σ d R M (fun S => ShellJoint.flag (tupleTest d K W U f S)) ≤
      exp (-(d:ℝ)/46080 * W.card) := by
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hN
  rw [(L1_eq hσ hL hd R _).2,mul_comm _ (W.card:ℝ),exp_nat_mul]
  exact tuple_bound hσ H hN M W U f hw hsep hu hs hf

theorem physical_sides (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (R : Site L → Gate Qubit)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v)) :
    L1 σ d R M (fun S => ∏ v ∈ W, ShellJoint.flag (v ∈ active d K S ∧ U v ∉ active d K S)) ≤
      exp (-(d:ℝ)/92160 * W.card) := by
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hN
  rw [(L1_eq hσ hL hd R _).2,mul_comm _ (W.card:ℝ),exp_nat_mul]
  have he (S : Finset ↥M) :
      (∏ v ∈ W, ShellJoint.flag (v ∈ active d K S ∧ U v ∉ active d K S)) =
      ShellJoint.flag (∀ v ∈ W, Exposed.selected K v (U v) (pattern d K S)) := by
    rw [ShellJoint.flag_all]
    exact prod_congr rfl fun v _ => by
      rw [selected_iff_active (by omega) H.positive hN]
  simp_rw [he]
  exact one_copy hσ H hN M W U hw hsep hu hs

/-- The signed determinant before absorbing the choices of neighbors. -/
theorem physical_expansion (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) (i j : ↥M) (W T : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K))
    (hT : T ⊆ W) (hsep : separated 5 T) (ht : W.card ≤ 25*T.card) :
    let a := (d:ℝ)/92160
    let x := 8 * 30^W.card * exp (-a*T.card/2)
    let y := 8 * exp (-(a/50-log 30)*W.card)
    Lcost σ d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) ≤ x ∧
      x ≤ y ∧ y ≤ 8 * exp (-(d:ℝ)/9216000 * W.card) := by
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hN
  have he : (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) =
      unionWeight (fun S : Finset ↥M => mark W (defects d K S)) := by
    funext p
    unfold unionWeight
    dsimp only
    rw [←ShellJoint.flag_all,mark,ShellJoint.flag]
    by_cases h : W ⊆ defects d K (occupied p)
    · rw [if_pos h,if_pos (Finset.subset_iff.mp h)]
    · rw [if_neg h,if_neg (fun hh => h (Finset.subset_iff.mpr hh))]
  rw [he,(Lcost_eq hσ hL hd R i j _).2,cost_union,mul_comm _ (W.card:ℝ),exp_nat_mul]
  exact defect_series hσ H hN i j W T hw hT hsep ht

theorem physical_joint (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) (i j : ↥M) (W : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K)) :
    Lcost σ d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) ≤
      8 * exp (-(d:ℝ)/9216000 * W.card) := by
  obtain ⟨c,_,_,hT,hs,ht⟩ := largest W
  obtain ⟨ha,hb,hc⟩ := physical_expansion hσ H hN R i j W _ hw hT hs ht
  exact ha.trans (hb.trans hc)

theorem physical_defect_cost (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) :
    (∫ S, bitSum σ d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) S
      ∂SpecialUnitary.productHaar (Index σ L d)) ≤ 2 * exp (-(d:ℝ)/9216000 * W.card) := by
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hN
  rw [(bit_normalization hσ hL hd R hij _).2]
  linarith only [physical_joint hσ H hN R i j W hw]

end
end Paper.RouteRectangles
