import Paper.ArxivPlanarDetailComponents
import Paper.ArxivPlanarDetailCost

/-!
# SM S3, lines 1433–1464. The component product and the final chain

The upper bound on the signed cost itself uses the short-distance
threshold in the paper. The unconditional covariance estimate for both
distance regimes is `Paper.ArxivDefect.hole`.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset Real FinalLayer Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit
open Paper.CycleCircuit.WalshCost (unionWeight)
open Paper.ReviewWhole (allNear components components_sum three_times split_activity factor beta)
open Paper.ReviewWhole.Variable (Width)
open Paper.ReviewSlide (block)
open Paper.RouteRectangles (Lcost)
open Paper.ArxivJoint (q)
open scoped Classical
noncomputable section

/-- The split on the actual components of a contributing W. This also
holds when several components are assigned to the same unread block. -/
theorem component_product {W P V : Labels} {z : ℝ} (hs : separate P)
    (hw : W ∈ family V (truth (allNear P))) (hz : 0 < z) (hu : z ≤ 1) :
    z^W.card ≤ exp (log z * P.card / 6) * ∏ C ∈ components W, (√z)^C.card := by
  rw [prod_pow_eq_pow_sum,components_sum]
  exact split_activity hz hu (three_times hs hw)

variable {σ : ℕ → Fin 4} {L d K : ℕ}

/-- The stronger inequality for the intermediate cost (SM 1460–1462).
The first three comparisons are uniform in the distance. Only the final
comparison bounds the long partition sum by a linear expression. -/
theorem physical_chain (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (hn : 1 ≤ ReviewSlide.count L d K)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : unread (block L d K) (insert i (insert j F)) P) (hs : separate P) :
    let S := insert i (insert j F)
    let a : ↥S := ⟨i,mem_insert_self _ _⟩
    let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    let C := Lcost σ d W S a b (unionWeight (weight d K a b P))
    let n := ReviewSlide.count L d K
    let r := blockGap (block L d K i) (block L d K j)
    let z := √(2*q d)
    let X := partitionZ (grid n) (truth (largeEvent r)) z
    let Y := partitionZ (grid n) (truth (allNear P)) z
    specialCov σ L d W F i j ≤ C/2 ∧ C/2 ≤ 4 * (X + Y + X*Y) ∧
      4 * (X + Y + X*Y) ≤ 4 * (2*X + Y) ∧
      (2 * (n:ℝ)^2 * (1/2:ℝ)^r ≤ 1 → 4 * (2*X + Y) ≤ 32 * factor (q d) n r P.card) := by
  intro S a b C n r z X Y
  have hab : a ≠ b := fun h => hij (congrArg Subtype.val h)
  obtain ⟨_,hd⟩ := ReviewWhole.Variable.size H hn
  obtain ⟨hq,hsmall,_,_⟩ := ArxivDefect.activity H.deep
  obtain ⟨h₁,_,_,h₂⟩ := physical_cover hσ hd H.positive hn hq.le
    (hsmall.trans (exp_le_one_iff.mpr (by norm_num))) W F i j P hij hi hj hp hu
    (ArxivJoint.joint hσ H he hn hab)
  obtain ⟨hz,_,hl,ht,hb⟩ := ReviewWhole.small_activity hq hsmall
  have hX : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have hY : Y ≤ exp (-beta z * P.card) := ReviewWhole.near_bound (grid n) hs hz (by linarith) ht hb
  have h₀ : 0 ≤ beta z := by unfold beta; positivity
  have hY' : Y ≤ 1 := hY.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀) (by positivity)))
  refine ⟨h₁,h₂,?_,?_⟩
  · linarith only [mul_le_of_le_one_right hX hY']
  · intro h
    have hX' : X ≤ 4 * (n:ℝ)^2 * (1/2:ℝ)^r := ReviewWhole.large_bound hz.le hl h
    rw [factor,ReviewWhole.distance_eq]
    change 4 * (2*X + Y) ≤ 32 * ((n:ℝ)^2 * (1/2:ℝ)^r + exp (-beta z * P.card))
    linarith only [hX',hY,exp_pos (-beta z * P.card)]

end
end Paper.ArxivPlanar
