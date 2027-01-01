import Paper.WholeCostDefs
import Paper.ColumnPair

/-!
# Joint use of the two physical two-point estimates

Each of two row families and one column family gives an independent lower
bound on the number of witnesses. Select a largest family before applying
the two-point estimate. The three families may overlap arbitrarily.
-/

set_option autoImplicit false

namespace Paper.WholeCost

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.CircuitDisintegration

noncomputable section

/-- One actual reveal, before taking the sum over reveals. -/
def PairEstimate (d : ℕ) : Prop :=
  ∀ (L w : ℕ), 1 ≤ N_of_Ld L d →
  ∀ (S : Finset (Site L)) (i j : ↥S) (P Q R : Labels),
    w + 1 ≤ natDist i.val.1.val j.val.1.val →
    Holes d S P Prod.fst → Holes d S Q Prod.snd → Holes d S R Prod.fst →
    pairMean (circuitFlipMeasure L d S)
      (fun u => marginalDist L d S u.1) Prod.snd i j ≤
      distance L d w + 16 * exp 1 * discount^(P.card + Q.card) * discount^R.card

/-- The same depth threshold works for all measured subsets and all three
families, since the row and column bounds use the same gate schedule. -/
theorem pair_estimate :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, PairEstimate d := by
  obtain ⟨d₁, hd₁, hrow⟩ := Paper.LocalEstimateConcrete.concrete_two_point_estimate
  obtain ⟨d₂, _, hcol⟩ := Paper.ColumnPair.concrete_two_point_estimate
  refine ⟨max d₁ d₂, hd₁.trans (le_max_left _ _), ?_⟩
  intro d hd L w hN S i j P Q R hgap hP hQ hR
  have h₁ := (le_max_left _ _).trans hd
  have h₂ := (le_max_right _ _).trans hd
  have hd1 : 1 ≤ d := by omega
  let r := natDist (blockOf L d i.val).1 (blockOf L d j.val).1
  obtain ⟨hspan, hr⟩ := row_dist_to_block_dist hd1 hN (x := i.val) (y := j.val) hgap
  have hdist : (w : ℝ) / side d - 1 ≤ r := by
    simpa only [side, Nat.cast_mul, Nat.cast_ofNat] using hr
  let m := max (max P.card Q.card) R.card
  have hbest : pairMean (circuitFlipMeasure L d S)
      (fun u => marginalDist L d S u.1) Prod.snd i j ≤
      16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-(1:ℝ)*r) + exp (-(1:ℝ)*m)) := by
    unfold m
    rcases max_choice (max P.card Q.card) R.card with hm | hm
    · rw [hm]
      rcases max_choice P.card Q.card with hc | hc
      · rw [hc]
        exact (hrow d h₁ L r hN S i j P hP.inside (fun x => hP.unread _ x.property)
          hP.distinct hspan).2
      · rw [hc]
        exact hcol d h₂ L r hN S i j Q hQ.inside (fun x => hQ.unread _ x.property)
          hQ.distinct hspan
    · rw [hm]
      exact (hrow d h₁ L r hN S i j R hR.inside (fun x => hR.unread _ x.property)
        hR.distinct hspan).2
  have hcount : exp (-(1:ℝ) * m) ≤ discount^(P.card+Q.card) * discount^R.card := by
    rw [discount_pow, discount_pow]
    exact BandAudit.row_column_discount zero_le_one
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  refine hbest.trans ?_
  rw [distance, mul_add, mul_assoc (16 * exp 1) (discount ^ _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by rw [neg_mul, one_mul]; exact neg_le_neg hdist))
        (sq_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hcount (by positivity))

end
end Paper.WholeCost
