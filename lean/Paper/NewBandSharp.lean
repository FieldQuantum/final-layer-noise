import Paper.NewBandExpansion
import Paper.LiteralScalePrior

/-!
# Both inequalities of the strengthened subset expansion

The weighted sum in SM 1804 is bounded directly. At each subset the row
witness family is the disjoint union of the old labels and the image of
that subset. All old column witnesses remain valid.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.GroupCost Paper.RoutePrior
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {L N D d w j : ℕ} {σ : ℕ → Fin 4} {P : Parameters} {β : ℝ}
  {G : Partition L N D} {i : Site L} {B Y E : Finset (Site L)}
  {R Q : Labels} {a : Fin j → Point}

theorem leaf (h : Available G B Y i w E R Q a) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (I : Finset (Fin j)) :
    let V := E ∪ I.biUnion (blocks G a)
    let Z := insert i (B ∪ (Y \ V))
    Holes G Z (R ∪ I.image a) Prod.fst ∧ Holes G Z Q Prod.snd ∧
    (R ∪ I.image a).card + Q.card = (R.card + Q.card) + I.card ∧
    (R ∪ I.image a).card + Q.card ≤ w := by
  intro V Z
  have ha : Function.Injective a := by
    intro k l hkl
    by_contra hn
    exact h.different k l hn (congrArg Prod.fst hkl)
  have hd : Disjoint R (I.image a) := by
    refine disjoint_left.mpr fun x hx hu => ?_
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    exact h.fresh k _ hx rfl
  have hc : (R ∪ I.image a).card + Q.card = (R.card + Q.card) + I.card := by
    rw [card_union_of_disjoint hd,card_image_of_injective _ ha]
    omega
  have hs : Z ⊆ insert i (B ∪ (Y \ E)) :=
    insert_subset_insert i (union_subset_union Subset.rfl
      (sdiff_subset_sdiff Subset.rfl subset_union_left))
  refine ⟨⟨?_,?_,?_⟩,h.cols.mono hs,hc,?_⟩
  · exact union_subset h.rows.inside (image_subset_iff.mpr fun k _ => h.grid k)
  · intro x hx hh
    rcases mem_union.mp hh with ho | hh
    · exact h.rows.unread x (hs hx) ho
    obtain ⟨k,hk,he⟩ := mem_image.mp hh
    have hv : x ∈ blockSites G (a k) := mem_filter.mpr ⟨mem_univ _,he.symm⟩
    have hy := (mem_sdiff.mp (h.free k hv)).1
    rcases mem_insert.mp hx with rfl | hx
    · exact hi hy
    rcases mem_union.mp hx with h₁ | h₂
    · exact disjoint_left.mp hBY h₁ hy
    exact (mem_sdiff.mp h₂).2 (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,hv⟩))
  · intro u hu v hv hne
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact h.rows.distinct u hu v hv hne
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hv
      exact (h.fresh k _ hu).symm
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact h.fresh k _ hv
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      obtain ⟨l,_,rfl⟩ := mem_image.mp hv
      exact h.different k l fun he => hne (congrArg a he)
  · have hm : I.card ≤ j := by simpa using card_le_univ I
    have := h.cap
    omega

theorem weighted (P : Parameters) (s : ℕ) (f : Finset (Fin j) → ℝ)
    (h : ∀ I, f I ≤ 2*P.B * P.ξ^(s+I.card)) :
    (∑ I : Finset (Fin j), (1-P.η)^(j-I.card) * (P.η/P.r)^I.card * f I) ≤
      2*P.B * P.ξ^s * alpha P^j := by
  have hr := ((exp_pos _).trans_le P.window).trans P.gap
  have hbin :
      (∑ I : Finset (Fin j), (P.η/P.r*P.ξ)^I.card * (1-P.η)^(j-I.card)) =
        alpha P^j := by
    unfold alpha
    simpa only [powerset_univ,card_univ,Fintype.card_fin,
      add_comm (P.η/P.r*P.ξ) (1-P.η)] using
      sum_pow_mul_eq_add_pow (P.η/P.r*P.ξ) (1-P.η) (univ : Finset (Fin j))
  rw [← hbin,Finset.mul_sum]
  refine sum_le_sum fun I _ => (mul_le_mul_of_nonneg_left (h I)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr P.mix_le) _)
      (pow_nonneg (div_nonneg P.mix.le hr.le) _))).trans_eq ?_
  rw [pow_add,mul_pow (P.η/P.r) P.ξ]
  ring

/-- SM 1801–1807. Both sides of the intermediate sum, at a common
physical partition with the full prior set and the two permanent
families of unread blocks. -/
theorem sharp (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : LiteralScale.Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (W : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L)
    (R Q : Labels) (a : Fin j → Point) :
    let B := blockWindow T G w i
    let Y := oldRegion G w (blockOf G i).1
    let f := F σ d W B Y i
    let v := ∑ I : Finset (Fin j),
      (1-P.η)^(j-I.card) * (P.η/P.r)^I.card * f (E ∪ I.biUnion (blocks G a))
    Available G B Y i w E R Q a →
    average f E (blocks G a) ≤ v ∧ v ≤ 2*P.B * P.ξ^(R.card+Q.card) * alpha P^j := by
  intro B Y f v h
  have hL : 2 ≤ L := by have := G.positive; omega
  have hBY : Disjoint B Y := blockWindow_disjoint_old G T w i
  have hi : i ∉ Y := not_mem_oldRegion G w i
  have hr := ((exp_pos _).trans_le P.window).trans P.gap
  refine ⟨powerset hσ hL hd W hBY hi hc.uniform hr P.mix.le P.mix_le
    (blocks G a) h.free (fun k => (blockSites_card_bounds G (h.grid k)).1)
    (fun k => (blockSites_card_bounds G (h.grid k)).2) ?_,?_⟩
  · intro k l hkl
    exact disjoint_left.mpr fun x hx hy => h.different k l hkl
      (congrArg Prod.fst ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  · refine weighted P (R.card+Q.card) (fun I => f (E ∪ I.biUnion (blocks G a))) ?_
    intro I
    obtain ⟨hr',hq,hcard,hcap⟩ := leaf h hBY hi I
    dsimp only [f]
    rw [← hcard,(integral_F hσ hL hd W hBY i _).2]
    apply absorb_once hwin hcap
    rw [hc.block_eq,hc.rate_eq,hc.discount_eq]
    exact RouteReveal.whole hp hb hw hbig T sdiff_subset hr' hq

end
end Paper.NewBand
