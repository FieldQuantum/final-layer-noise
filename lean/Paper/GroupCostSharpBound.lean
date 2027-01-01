import Paper.GroupCostSharpSum

/-! The whole-group estimate with the shell exponent β/3. The constant
from the common rate-one proof still applies for every β ≥ 1. -/
set_option autoImplicit false
namespace Paper.GroupCost
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.GroupOrder Paper.BandClosure Paper.CycleCircuit
noncomputable section

variable {L N D d w : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D} {β : ℝ}
  {B C : Finset (Site L)} {i : Site L} {P Q E : Labels}

private theorem sharpCoefficients (D : ℕ) :
    144 * exp 1 * exp 1 ≤ bound D ∧
    144 * exp 1 * (1 + (D:ℝ)^2/(1-discount)) ≤ bound D := by
  have hpos := sub_pos.mpr discount_lt_one
  have hnn : 0 ≤ (D:ℝ)^2/(1-discount) := by positivity
  have hle : 144 * exp 1 * (exp 1 + 1 + (D:ℝ)^2/(1-discount)) ≤ bound D :=
    le_add_of_nonneg_left (by norm_num)
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hle
  · exact (mul_le_mul_of_nonneg_left (by linarith [exp_pos 1]) (by positivity)).trans hle

/-- Whole-block bound at a depth with the concrete two-point estimates.
The surviving set C is arbitrary. The blocks in P have different rows and
those in Q have different columns. Only these two separate forms of
injectivity are required. -/
theorem SharpPairEstimate.whole_at (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart G (blockOf G i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart G ((blockOf G i).1 + 1))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual σ L d B C i ≤ bound D * (sites L * exp (-rate D*w) +
      sharpDiscount β ^(P.card + Q.card)) := by
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have hv := sharpDiscount_pos β
  rcases le_total 1 (sites L * exp (-rate D*w)) with hshort | hwin
  · have hBC : Disjoint B C := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact not_lt_of_ge (hB x (mem_insert_of_mem hx)).1 (mem_filter.mp (hC hy)).2
    exact (meanResidual_le_two hBC).trans ((bound_two D).trans
      (le_mul_of_one_le_right (bound_nonneg D)
        (hshort.trans (le_add_of_nonneg_right (by positivity)))))
  have hsites : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hs
  have hfrac : (D:ℝ)^2 / (1 - sharpDiscount β) ≤ (D:ℝ)^2 / (1 - discount) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr discount_lt_one)
      (sub_le_sub_left (sharpDiscount_le hb) 1)
  have hres := (mul_le_mul hsites (pow_le_pow_left₀ hv.le (sharpDiscount_le hb)
    (outsideRows G w (blockOf G i).1).card) (pow_nonneg hv.le _) (Nat.cast_nonneg _)).trans
    (long_reserves G hk hw hbig hwin)
  have hdist := mul_le_mul hsites (long_distance G hwin) (distance_nonneg _ _ _)
    (Nat.cast_nonneg _)
  obtain ⟨hc₁,hc₂⟩ := sharpCoefficients D
  refine (hp.sum_reveals (zero_lt_one.trans_le hb) hi hB hC hP hQ).trans ?_
  rw [mul_add (bound D)]
  apply add_le_add
  · refine hdist.trans ?_
    rw [mul_left_comm (sites L) (144 * exp 1 * exp 1)]
    exact mul_le_mul_of_nonneg_right hc₁ (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
  · refine (mul_le_mul_of_nonneg_left (add_le_add hres hfrac) (by positivity)).trans ?_
    rw [mul_right_comm (144 * exp 1)]
    exact mul_le_mul_of_nonneg_right hc₂ (pow_nonneg hv.le _)

/-- Count all permanent witnesses, without capping at the window or assuming
that the window is large enough to make the resulting estimate nontrivial. -/
theorem SharpPairEstimate.deleted_uncapped (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (T : Finset (Site L)) (i : Site L)
    (hgrid : E ⊆ grid N)
    (hpast : ∀ p ∈ E, p.1 ∈ pastRows G w (blockOf G i).1)
    (hdist : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → a.1 ≠ b.1) :
    meanResidual σ L d (blockWindow T G w i)
      (oldRegion G w (blockOf G i).1 \ E.biUnion (blockSites G)) i ≤
      bound D * (sites L * exp (-rate D*w) +
        sharpDiscount β ^ ((N - ((blockOf G i).1 + 1)) +
          (N - ((blockOf G i).2 + 1)) + E.card)) := by
  obtain ⟨P,hcardP,hP⟩ := deleted_rows G T i hgrid hpast hdist
  obtain ⟨Q,hcardQ,hQ⟩ := right_columns G T i
    (sdiff_subset (t := E.biUnion (blockSites G)) (s := oldRegion G w (blockOf G i).1))
  refine (hp.whole_at hb hw hbig (not_mem_blockWindow G T w i)
    (blockWindow_strip G T w i) sdiff_subset hP hQ).trans_eq ?_
  rw [hcardP, hcardQ, Nat.add_right_comm _ E.card]

theorem SharpPairEstimate.deleted_of_rate (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β) {lam : ℝ}
    (hlam : lam ≤ rate D) : Deleted σ G d (bound D) lam (sharpDiscount β) := by
  intro w hw hbig _ T i E hgrid hpast hdist
  refine (hp.deleted_uncapped hb hw hbig T i hgrid hpast hdist).trans ?_
  apply mul_le_mul_of_nonneg_left _ (bound_nonneg D)
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) ?_
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hlam) (Nat.cast_nonneg _)
  · exact pow_le_pow_of_le_one (sharpDiscount_pos β).le (sharpDiscount_le hb |>.trans discount_lt_one.le)
      (Nat.add_le_add_right (min_le_right _ _) _)

end
end Paper.GroupCost
