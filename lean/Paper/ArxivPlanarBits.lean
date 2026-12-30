import Paper.ArxivPlanarPair
import Paper.ArxivPartition

/-!
# SM S3. Signed and normalized determinants in physical measurement bases

The fixed-record identities use the very same SU(4) circuit on both
sides. The conversion to bit probabilities includes the four choices
of the two unused endpoint signs. The joint estimate for a prescribed
set therefore has prefactor 2 in the normalization of Methods.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset MeasureTheory Real FinalLayer Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit
open Paper.SpecialUnitary
open Paper.CycleCircuit.WalshCost (D exterior unionWeight cost_union)
open Paper.ReviewSlide (block)
open Paper.ReviewWhole (outside bitD allNear)
open Paper.RouteRectangles (bitSum bit_normalization Lcost Lcost_eq)
open Paper.ShellCut (flipMeasure table)
open Paper.ArxivJoint (prescribed prescribed_mark)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)} {P : Labels} {q : ℝ}

/-- Exact signed union at each physical circuit and each record. -/
theorem measurement_identity (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L)
    (hd : 4 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (W : Site L → Gate Qubit) (i j : ↥M) (U : Index σ L d → SU4) (z : ↥M → Bool) :
    let m := exterior (walsh (Local.Plan.subLaw M (measurement σ L d W U))) z i j
    D m i j (unionWeight (weight d K i j P)) = D m i j (fun _ => 1) := by
  rw [measurement,state_absorb_singles hσ hL hd]
  exact exterior_identity (by omega) hk hn hp hu i j (σ := σ)
    (fun k => absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) W k * embed U k) z

theorem bit_identity (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d) (hk : 1 ≤ K)
    (hn : 1 ≤ ReviewSlide.count L d K) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : ∀ x : ↥M, block L d K x.val ∉ P) (W : Site L → Gate Qubit)
    {i j : ↥M} (hij : i ≠ j) (U : Index σ L d → SU4) (z : ↥(outside i j) → Bool) :
    let m := walsh (Local.Plan.subLaw M (measurement σ L d W U))
    bitD m i j (unionWeight (weight d K i j P)) z = bitD m i j (fun _ => 1) z := by
  have hL := size_of_endpoints (show i.val ≠ j.val from fun e => hij (Subtype.ext e))
  simp only [bitD,measurement_identity hσ hL hd hk hn hp hu W i j U]

/-- Cost of a prescribed set of dense/sparse marks, including the
empty set. This statement does not require q to be small. -/
theorem prescribed_bits (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (H : Joint (flipMeasure σ L d M) (table σ L d M) i j
      (grid (ReviewSlide.count L d K)) (marks d K) q)
    (W : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K)) :
    let g := prescribed d K W (M := M)
    let C := Lcost σ d R M i j g
    let B := bitSum σ d R M i j g
    let E := ∫ U, B U ∂productHaar (Index σ L d)
    Integrable B (productHaar (Index σ L d)) ∧ E = C / 4 ∧
      C ≤ 8 * q^W.card ∧ E ≤ 2 * q^W.card := by
  intro g C B E
  have hL := size_of_endpoints (show i.val ≠ j.val from fun e => hij (Subtype.ext e))
  obtain ⟨hi,he⟩ := bit_normalization hσ hL hd R hij g
  have he' : E = C / 4 := he.trans (show (1/4:ℝ) * C = C / 4 by ring)
  have hc : C ≤ 8 * q^W.card := by
    have hg : g = unionWeight (fun S : Finset ↥M => mark W (marks d K S)) :=
      funext (prescribed_mark d K W)
    unfold C
    rw [hg,(Lcost_eq hσ hL hd R i j _).2,cost_union]
    exact H.estimate W hw
  exact ⟨hi,he',hc,by linarith only [he',hc]⟩

/-- The physical inclusion–exclusion estimate needs the joint bound only
for this one measured marginal and this one pair. No distinct-row
hypothesis is used until the partition sums are estimated. -/
theorem physical_cover (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d) (hk : 1 ≤ K)
    (hn : 1 ≤ ReviewSlide.count L d K) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : unread (block L d K) (insert i (insert j F)) P) :
    let S := insert i (insert j F)
    let a : ↥S := ⟨i,mem_insert_self _ _⟩
    let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    let g := unionWeight (weight d K a b P)
    let C := Lcost σ d W S a b g
    let E := ∫ U, bitSum σ d W S a b g U ∂productHaar (Index σ L d)
    let R := blockGap (block L d K i) (block L d K j)
    let z := √(2*q)
    let X := partitionZ (grid (ReviewSlide.count L d K)) (truth (largeEvent R)) z
    let Y := partitionZ (grid (ReviewSlide.count L d K)) (truth (allNear P)) z
    Joint (flipMeasure σ L d S) (table σ L d S) a b
      (grid (ReviewSlide.count L d K)) (marks d K) q →
    specialCov σ L d W F i j ≤ C/2 ∧ specialDelta σ L d W F i j ≤ E ∧
      E = C/4 ∧ C/2 ≤ 4 * (X + Y + X*Y) := by
  intro S a b g C E R z X Y H
  have hL := size_of_endpoints hij
  have hab : a ≠ b := fun h => hij (congrArg Subtype.val h)
  rw [unread_iff] at hu
  obtain ⟨h₁,h₂⟩ := measured_cover (by omega) hk hn hp (fun x => hu x.val x.property) H hq hq'
  have hc : C = ∫ u, rootCost (table σ L d S) a b (weight d K a b P) u
      ∂flipMeasure σ L d S := by
    unfold C g
    rw [(Lcost_eq hσ hL hd W a b _).2,cost_union]
    rfl
  have he : E = C / 4 := (bit_normalization hσ hL hd W hab g).2.trans
    (show (1/4:ℝ) * C = C / 4 by ring)
  have hspin : specialCov σ L d W F i j ≤ C/2 := by
    rw [hc,(specialCov_transfer hσ hL hd W hj i).2,
      GroupCost.meanResidual_singleton_eq_pairMean hij hi hj]
    exact h₁
  refine ⟨hspin,?_,he,by rw [hc]; exact h₂⟩
  rw [specialCov_eq_delta] at hspin
  linarith only [he,hspin]

end
end Paper.ArxivPlanar
