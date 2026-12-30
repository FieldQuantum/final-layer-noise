import Paper.RouteRevealOrder

/-!
# Summing the sites in actual reserved groups

SM S4, lines 1644–1672, and S11, lines 3296–3302. The first segment
includes sites of any partially available group row. Only complete past
rows have a release, so the finite sum has exactly b terms, even though
the first segment benefits from all M complete exterior rows.
-/
set_option autoImplicit false
namespace Paper.RouteReveal
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.GroupCost Paper.BandClosure
open Paper.WholeCost (radius along)
noncomputable section

variable {L N D d w : ℕ} {σ : ℕ → Fin 4} {β : ℝ} {G : Partition L N D}
  {C : Finset (Site L)} {i : Site L} {P Q : Labels}

theorem card_le_sites (S : Finset (Site L)) : (S.card:ℝ) ≤ sites L := by
  have h : S.card ≤ L^2 := by simpa [Site,sq] using card_le_univ S
  exact_mod_cast h

/-- The order can be chosen before the gates and outcomes. Neither f
nor any of the permanent witnesses is added to the number of releases. -/
theorem reserve_order (hb : 0 ≤ β) (T : Finset (Site L))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (blockWindow T G w i ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (blockWindow T G w i ∪ C)) Q Prod.snd) :
    ∃ xs : List (Site L), xs.Nodup ∧ xs.toFinset = C ∧
      along (charge G β i) (blockWindow T G w i) xs ≤
        sharpDiscount β^(P.card+Q.card) *
          (sites L * sharpDiscount β^(outsideRows G w (blockOf G i).1).card +
            (D:ℝ)^2 * ∑ q ∈ range (pastRows G w (blockOf G i).1).card, sharpDiscount β^q) := by
  let k := (blockOf G i).1
  let S := pastRows G w k
  let O := outsideRows G w k
  have hf : Disjoint ((O \ S).biUnion (reserve G)) C := by
    refine disjoint_left.mpr fun x hx hxc => ?_
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    have hj' := (mem_union.mp (mem_sdiff.mp hj).1).resolve_left (mem_sdiff.mp hj).2
    have hjf : k < j := (mem_Ico.mp hj').1
    exact disjoint_left.mp (future_disjoint G T w i hjf 0) hxj
      (mem_insert_of_mem (mem_union_right _ (hC hxc)))
  have hv := (sharpDiscount_pos β).le
  have h := Methods.finite_releases S O (reserve G) (blockWindow T G w i) C (charge G β i)
    (pow_nonneg hv (P.card+Q.card)) hv subset_union_left hf (M := (D:ℝ)^2)
    (fun j _ => by exact_mod_cast blockSites_card_le G (j,0))
  have hstep : ∀ R ⊆ O, ∀ (X : Finset (Site L)) (ys : List (Site L)),
      ys.Nodup → X ∪ ys.toFinset ⊆ C → Disjoint (R.biUnion (reserve G)) (X ∪ ys.toFinset) →
      along (charge G β i) (blockWindow T G w i ∪ X) ys ≤
        (ys.toFinset.card:ℝ) * (sharpDiscount β^(P.card+Q.card)*sharpDiscount β^R.card) := by
    intro R hR X ys hys hsub hdis
    obtain ⟨A,hcard,hA⟩ := reserve_holes (blockWindow_strip G T w i) hR hdis
    have hsub' := insert_subset_insert i
      (union_subset_union (Subset.rfl (s := blockWindow T G w i)) hsub)
    rw [← union_assoc] at hsub' hA
    rw [← hcard]
    exact segment hb hys (hP.mono hsub') (hQ.mono hsub') hA
  obtain ⟨xs,hxs,he,hs⟩ := h hstep
  exact ⟨xs,hxs,he,hs.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (card_le_sites C) (pow_nonneg hv _)) le_rfl)
    (pow_nonneg hv _))⟩

/-- Sum both terms on the very same order. No lower bound on w is used. -/
theorem finite_sum (hp : SharpPairEstimate σ G d β) (hb : 0 ≤ β) (T : Finset (Site L))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (blockWindow T G w i ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (blockWindow T G w i ∪ C)) Q Prod.snd) :
    meanResidual σ L d (blockWindow T G w i) C i ≤
      distanceCoefficient D * (sites L * exp (-rate D*w)) +
      144 * exp 1 * sharpDiscount β^(P.card+Q.card) *
        (sites L * sharpDiscount β^(outsideRows G w (blockOf G i).1).card +
          (D:ℝ)^2 * ∑ q ∈ range (pastRows G w (blockOf G i).1).card, sharpDiscount β^q) := by
  obtain ⟨xs,hxs,he,hc⟩ := reserve_order hb T hC hP hQ
  have hB : Disjoint (blockWindow T G w i) xs.toFinset := by
    rw [he]
    exact (blockWindow_disjoint_old G T w i).mono_right hC
  have hi : i ∉ xs.toFinset := by
    rw [he]
    exact fun hi => not_mem_oldRegion G w i (hC hi)
  have horder := any_order hp (not_mem_blockWindow G T w i) hxs hB hi
  have hgap (j : Site L) (hj : j ∈ C) : w < radius i j :=
    lt_of_lt_of_le (oldRegion_gap G (hC hj)) (le_max_left _ _)
  rw [he,mul_add] at horder
  refine horder.trans (add_le_add (distance_sum G hgap) ?_)
  rw [mul_assoc (144*exp 1)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

def reserveCoefficient (D : ℕ) (β : ℝ) : ℝ :=
  144*exp 1 * (72*(D:ℝ)^2 + (D:ℝ)^2/(1-sharpDiscount β))

theorem coefficients_nonneg (D : ℕ) (hb : 0 < β) :
    0 ≤ distanceCoefficient D ∧ 0 ≤ reserveCoefficient D β := by
  have := sub_pos.mpr (sharpDiscount_lt_one hb)
  unfold distanceCoefficient reserveCoefficient
  constructor <;> positivity

/-- The grouped whole-omission bound follows from the finite release sum.
The constant is uniform in the lattice size, group shapes, order and mask. -/
theorem whole (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (T : Finset (Site L))
    (hC : C ⊆ oldRegion G w (blockOf G i).1)
    (hP : Holes G (insert i (blockWindow T G w i ∪ C)) P Prod.fst)
    (hQ : Holes G (insert i (blockWindow T G w i ∪ C)) Q Prod.snd) :
    meanResidual σ L d (blockWindow T G w i) C i ≤
      (distanceCoefficient D + reserveCoefficient D β) *
        (sites L * exp (-rate D*w) + sharpDiscount β^(P.card+Q.card)) := by
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have hpβ := zero_lt_one.trans_le hb
  have hv := (sharpDiscount_pos β).le
  have hfirst := unread_first hb (complete_rows_lower G hk hw hbig)
  rw [← sharpDiscount_pow] at hfirst
  have hres := add_le_add hfirst
    ((mul_le_mul_of_nonneg_left (BandAudit.finite_geom hv (sharpDiscount_lt_one hpβ)
      (pastRows G w (blockOf G i).1).card) (sq_nonneg (D:ℝ))).trans_eq
        (show _ = (D:ℝ)^2 / (1-sharpDiscount β) by ring))
  have hv' := pow_nonneg hv (P.card+Q.card)
  obtain ⟨hdist,hrsv⟩ := coefficients_nonneg D hpβ
  have hn : 0 ≤ sites L * exp (-rate D*w) := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  refine (finite_sum hp hpβ.le T hC hP hQ).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hres (mul_nonneg (by positivity) hv'))).trans ?_)
  have h₁ := mul_nonneg hdist hv'
  have h₂ := mul_nonneg hrsv hn
  unfold reserveCoefficient at h₂ ⊢
  linarith only [h₁,h₂]

end
end Paper.RouteReveal
