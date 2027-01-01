import Paper.GroupCostDefs
import Paper.GroupCostCriterion
import Paper.WholeCostReserve

/-! Combine permanent row, permanent column and temporarily reserved row
witnesses. Each application of the physical estimate sees only one injective
family, so no mutual disjointness of the families is required. -/
set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CoarseGrid Paper.GroupOrder
noncomputable section

variable {L N D d : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D}

structure Holes (G : Partition L N D) (S : Finset (Site L)) (P : Labels)
    (coord : Point → ℕ) : Prop where
  inside : P ⊆ grid N
  unread : ∀ x ∈ S, blockOf G x ∉ P
  distinct : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → coord a ≠ coord b

theorem Holes.mono {S T : Finset (Site L)} {P : Labels} {coord : Point → ℕ}
    (h : Holes G S P coord) (hT : T ⊆ S) : Holes G T P coord :=
  ⟨h.inside, fun x hx => h.unread x (hT hx), h.distinct⟩

abbrev discount := WholeCost.discount

theorem discount_pos : 0 < discount := WholeCost.discount_pos

theorem discount_lt_one : discount < 1 := WholeCost.discount_lt_one

theorem discount_pow (m : ℕ) : discount ^ m = exp (-(1:ℝ)/3 * m) :=
  WholeCost.discount_pow m

def rate (D : ℕ) : ℝ := 1 / (2 * (D : ℝ))

theorem rate_pos (hD : 1 ≤ D) : 0 < rate D := by
  have h : (0:ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  unfold rate
  positivity

def distance (N D w : ℕ) : ℝ :=
  144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)))

theorem distance_nonneg (N D w : ℕ) : 0 ≤ distance N D w := by
  unfold distance
  positivity

def bound (D : ℕ) : ℝ :=
  2 + 144 * exp 1 * (exp 1 + 1 + (D : ℝ)^2 / (1-discount))

theorem bound_two (D : ℕ) : 2 ≤ bound D := by
  have h := sub_pos.mpr discount_lt_one
  exact le_add_of_nonneg_right (by positivity)

theorem bound_nonneg (D : ℕ) : 0 ≤ bound D := (by norm_num : (0:ℝ) ≤ 2).trans (bound_two D)


/-- Take the largest of the three witness families. -/
theorem PairEstimate.per_reveal (hp : PairEstimate σ G d)
    (w : ℕ) (S : Finset (Site L)) (i j : ↥S) (P Q R : Labels)
    (hgap : w + 1 ≤ natDist i.val.1.val j.val.1.val)
    (hP : Holes G S P Prod.fst) (hQ : Holes G S Q Prod.snd)
    (hR : Holes G S R Prod.fst) :
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      distance N D w + 144 * exp 1 * discount^(P.card + Q.card) * discount^R.card := by
  let r := natDist (blockOf G i.val).1 (blockOf G j.val).1
  obtain ⟨hspan, hdist⟩ := row_dist_to_block_dist G (x := i.val) (y := j.val) hgap
  let m := max (max P.card Q.card) R.card
  have hbest : pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((N : ℝ)^2 * exp (-(r:ℝ)) + exp (-(m:ℝ))) := by
    unfold m
    rcases max_choice (max P.card Q.card) R.card with hm | hm
    · rw [hm]
      rcases max_choice P.card Q.card with hc | hc
      · rw [hc]
        exact hp S i j r hspan P hP.inside hP.unread _ (Or.inl rfl) hP.distinct
      · rw [hc]
        exact hp S i j r hspan Q hQ.inside hQ.unread _ (Or.inr rfl) hQ.distinct
    · rw [hm]
      exact hp S i j r hspan R hR.inside hR.unread _ (Or.inl rfl) hR.distinct
  have hcount : exp (-(m:ℝ)) ≤ discount^(P.card+Q.card) * discount^R.card := by
    rw [discount_pow, discount_pow, ← one_mul (m:ℝ), ← neg_mul]
    exact BandAudit.row_column_discount zero_le_one
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  refine hbest.trans ?_
  rw [distance, mul_add, mul_assoc (144 * exp 1) (discount ^ _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hdist))
        (sq_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hcount (by positivity))

end
end Paper.GroupCost
