import Paper.GroupCostSharpSeries

/-! Grouped reveal estimates retaining β/3 at each release, including
every intermediate conditioning set with both endpoints inserted. -/
set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CoarseGrid Paper.GroupOrder Paper.BandClosure
open Paper.CycleCircuit
open Paper.WholeCost (reserve_telescope)
noncomputable section

variable {L N D d w : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D} {β : ℝ}

/-- Take the largest of the three witness families. -/
theorem SharpPairEstimate.per_reveal (hp : SharpPairEstimate σ G d β) (hb : 0 < β)
    (w : ℕ) (S : Finset (Site L)) (i j : ↥S) (P Q R : Labels)
    (hgap : w + 1 ≤ natDist i.val.1.val j.val.1.val)
    (hP : Holes G S P Prod.fst) (hQ : Holes G S Q Prod.snd)
    (hR : Holes G S R Prod.fst) :
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      distance N D w + 144 * exp 1 * sharpDiscount β ^(P.card + Q.card) * sharpDiscount β ^R.card := by
  let r := natDist (blockOf G i.val).1 (blockOf G j.val).1
  obtain ⟨hspan, hdist⟩ := row_dist_to_block_dist G (x := i.val) (y := j.val) hgap
  let m := max (max P.card Q.card) R.card
  have hbest : pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((N : ℝ)^2 * exp (-(r:ℝ)) + exp (-β * (m:ℝ))) := by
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
  have hcount : exp (-β * (m:ℝ)) ≤ sharpDiscount β ^(P.card+Q.card) * sharpDiscount β ^R.card := by
    rw [sharpDiscount_pow, sharpDiscount_pow]
    exact BandAudit.row_column_discount hb.le
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  refine hbest.trans ?_
  rw [distance, mul_add, mul_assoc (144 * exp 1) (sharpDiscount β ^ _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hdist))
        (sq_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hcount (by positivity))

variable {B C X Y : Finset (Site L)} {i : Site L}
  {P Q : Labels} {R : Finset ℕ}

/-- The cost from X to Y, with all known sites fixed. The permanent
row and column witnesses may overlap the remaining reserves. -/
theorem SharpPairEstimate.batch (hp : SharpPairEstimate σ G d β) (hb : 0 < β)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart G (blockOf G i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart G ((blockOf G i).1 + 1))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (B ∪ C)) Q Prod.snd)
    (hR : R ⊆ outsideRows G w (blockOf G i).1)
    (hXY : X ⊆ Y) (hYC : Y ⊆ C) (hRY : Disjoint (R.biUnion (reserve G)) Y) :
    meanResidual σ L d B Y i ≤ meanResidual σ L d B X i +
      ((Y \ X).card : ℝ) * (distance N D w +
        144 * exp 1 * sharpDiscount β ^(P.card + Q.card) * sharpDiscount β ^R.card) := by
  obtain ⟨A, hcard, hA⟩ := reserve_holes hB hR hRY
  have hBY : Disjoint B Y := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge (hB x (mem_insert_of_mem hx)).1 (mem_filter.mp (hC (hYC hy))).2
  have hiY : i ∉ Y := fun hy => not_mem_oldRegion G w i (hC (hYC hy))
  have hiX : i ∉ B ∪ X := fun h => (mem_union.mp h).elim hi (fun hx => hiY (hXY hx))
  have hdiff : Disjoint B (Y \ X) := hBY.mono_right sdiff_subset
  have hsum := meanResidual_union_le_add (σ := σ) (d := d) i (hBY.mono_right hXY) hdiff
    Finset.disjoint_sdiff
  rw [union_sdiff_of_subset hXY] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  apply meanResidual_le_card_mul (disjoint_union_left.mpr ⟨hdiff, Finset.disjoint_sdiff⟩)
    hiX (fun h => hiY (mem_sdiff.mp h).1)
  intro S a b ha hbC hS
  rw [union_assoc, union_sdiff_of_subset hXY] at hS
  have hsub := hS.trans (insert_subset_insert i (union_subset_union Subset.rfl hYC))
  have hgap : w+1 ≤ natDist a.val.1.val b.val.1.val := by
    rw [ha]
    exact oldRegion_gap G (hC (hYC (mem_sdiff.mp hbC).1))
  rw [← hcard]
  exact hp.per_reveal hb w S a b P Q A hgap (hP.mono hsub) (hQ.mono hsub) (hA.mono hS)

/-- Sum the costs of every batch, retaining the exact number of charged
sites in the distance term and a uniform geometric sum for the reserves. -/
theorem SharpPairEstimate.sum_reveals (hp : SharpPairEstimate σ G d β) (hb : 0 < β)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart G (blockOf G i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart G ((blockOf G i).1 + 1))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual σ L d B C i ≤ (C.card : ℝ) * distance N D w +
      144 * exp 1 * sharpDiscount β ^(P.card + Q.card) *
        ((C.card : ℝ) * sharpDiscount β ^(outsideRows G w (blockOf G i).1).card +
          (D : ℝ)^2 / (1-sharpDiscount β)) := by
  have hv := sharpDiscount_pos β
  refine reserve_telescope _ (reserve G) C (fun Y => meanResidual σ L d B Y i)
    (by positivity) hv.le (sharpDiscount_lt_one hb) (sq_nonneg _) ?_
    (meanResidual_empty _ _ _ _ _) ?_
  · intro j _
    exact_mod_cast blockSites_card_le G (j,0)
  · intro R hR X Y hXY hYC hRY
    exact hp.batch hb hi hB hC hP hQ hR hXY hYC hRY

/-- The grouped sum in S11 with the infinite geometric series written out. -/
theorem SharpPairEstimate.sum_reveals_series (hp : SharpPairEstimate σ G d β) (hb : 0 < β)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart G (blockOf G i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart G ((blockOf G i).1 + 1))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual σ L d B C i ≤ sites L * distance N D w +
      144 * exp 1 * (exp (-β/3 * (↑(P.card + Q.card) : ℝ)) *
        (sites L * exp (-β/3 * (outsideRows G w (blockOf G i).1).card) +
          (D:ℝ)^2 * ∑' q : ℕ, exp (-β/3 * q))) := by
  have hsites : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site,sq] using card_le_univ C
    exact_mod_cast hs
  rw [sharp_series hb,← div_eq_mul_inv,← mul_assoc (144 * exp 1)]
  refine (hp.sum_reveals hb hi hB hC hP hQ).trans ?_
  rw [sharpDiscount_pow,sharpDiscount_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right hsites (distance_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hsites (exp_pos _).le) le_rfl) (by positivity))

end
end Paper.GroupCost
