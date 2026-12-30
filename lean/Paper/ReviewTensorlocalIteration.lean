import Paper.ReviewTensorlocalTarget
import Paper.ReviewTensorlocalGeometry
import Paper.BlockIterationPhysical
import Paper.WholeCostPhysical

/-!
# Methods, the iteration after arbitrary prior deletions

Allow arbitrary permanently unread blocks and arbitrary prior deletion E.
At each leaf the new rows are adjoined to the old row witnesses. Only the
remaining sites are then used to evaluate the conditional prediction.
-/
set_option autoImplicit false
namespace Paper.Methods

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.BlockIteration
open Paper.WholeCost
noncomputable section

variable {L d w m : ℕ}

/-- Explicitly select the discount and the averaging parameter before
specifying the grid or the loss probability. -/
theorem choose_parameters (hd : 1 ≤ d) :
    ∃ H : Parameters, H.D = side d ∧ H.A = distanceCoefficient d + 16*exp 1 ∧
      H.B = bound d ∧ H.lam = WholeCost.rate d ∧ H.v = discount ∧
      H.ξ = exp (-min (H.lam/2) (1/3)) ∧ H.r = (1+H.ξ)/2 ∧
      H.ξ < alpha H ∧ alpha H < 1 ∧
      ∀ k : ℕ, 0 < k → k ≤ (side d)^2 → H.η ≤ lossRate k H.r := by
  let v := WholeCost.rate d
  let x := exp (-min (v/2) (1/3))
  have hv : 0 < v := WholeCost.rate_pos hd
  have hx : x < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_min (by positivity) (by norm_num)))
  have hx0 : 0 < x := exp_pos _
  have hdisc : discount ≤ x := by
    unfold discount x
    rw [neg_div]
    exact exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  have hwin : exp (-v/2) ≤ x := by
    rw [neg_div]
    exact exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have hr : x < (1+x)/2 := by linarith only [hx]
  have hr' : (1+x)/2 < 1 := by linarith only [hx]
  have hside := side_pos hd
  obtain ⟨η,hη,hη',hu⟩ := BlockDeletion.uniform_rate
    (pow_pos (show 0 < side d from hside) 2) (hx0.trans hr) hr'
  let H : Parameters := ⟨side d,distanceCoefficient d + 16*exp 1,bound d,v,discount,x,
    η,(1+x)/2,hside,by unfold distanceCoefficient; positivity,bound_nonneg d,hv,
    discount_pos.le,hdisc,hwin,hη,hη'.le,hr,hr'⟩
  exact ⟨H,rfl,rfl,rfl,rfl,rfl,rfl,rfl,xi_lt_alpha H,(alpha_bounds H).2,hu⟩

/-- The new labels may occur in arbitrary additional rows so long as the
blocks are fully available for deletion at the start of the iteration. -/
theorem add_witnesses {B Y E : Finset (Site L)} {P : Labels} {i : Site L}
    (hP : Holes d (insert i (B ∪ (Y \ E))) P Prod.fst) (hi : i ∉ Y) (hBY : Disjoint B Y)
    (label : Fin m → Point) (hgrid : ∀ j, label j ∈ grid (N_of_Ld L d))
    (hsub : ∀ j, blockSites L d (label j) ⊆ Y \ E)
    (hrows : ∀ j k, j ≠ k → (label j).1 ≠ (label k).1)
    (hnew : ∀ j p, p ∈ P → (label j).1 ≠ p.1)
    (C : Finset (Fin m)) :
    let Z := C.biUnion (fun j => blockSites L d (label j))
    ∃ P' : Labels, P'.card = P.card + C.card ∧
      Holes d (insert i (B ∪ (Y \ (E ∪ Z)))) P' Prod.fst := by
  intro Z
  have hinj : Function.Injective label := by
    intro j k he
    by_contra h
    exact hrows j k h (congrArg Prod.fst he)
  have hdj : Disjoint P (C.image label) := by
    refine disjoint_left.mpr fun p hp hx => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hnew j _ hp rfl
  refine ⟨P ∪ C.image label, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdj,card_image_of_injective C hinj]
  · exact union_subset hP.inside (fun _ h => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact hgrid j)
  · intro x hx hb
    rcases mem_union.mp hb with hb|hb
    · exact hP.unread x (insert_subset_insert i (union_subset_union Subset.rfl
        (sdiff_subset_sdiff Subset.rfl subset_union_left)) hx) hb
    · obtain ⟨j,hj,he⟩ := mem_image.mp hb
      have hxj : x ∈ blockSites L d (label j) := mem_filter.mpr ⟨mem_univ _,he.symm⟩
      have hxy := (mem_sdiff.mp (hsub j hxj)).1
      have hxz : x ∈ Z := mem_biUnion.mpr ⟨j,hj,hxj⟩
      rcases mem_insert.mp hx with rfl | h
      · exact hi hxy
      rcases mem_union.mp h with h|h
      · exact disjoint_left.mp hBY h hxy
      · exact (mem_sdiff.mp h).2 (mem_union_right _ hxz)
  · intro a ha b hb hne he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hP.distinct a ha b hb hne he
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact hnew j a ha he.symm
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact hnew j b hb he
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      obtain ⟨k,_,rfl⟩ := mem_image.mp hb
      exact hrows _ _ (fun h => hne (congrArg label h)) he

/-- The entire physical iteration for an arbitrary prior deletion and
arbitrary row and column witnesses, with no deterministic leaf assumption. -/
theorem compare_after_deletions
    (hd : 4 ≤ d) (hp : PairEstimate d) (H : Parameters)
    (hB : H.B = bound d) (hr : H.lam = WholeCost.rate d) (hv : H.v = discount)
    (hu : ∀ k : ℕ, 0 < k → k ≤ (side d)^2 → H.η ≤ lossRate k H.r)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-H.lam/2*w) ≤ 1)
    (R : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L) (P Q : Labels)
    (label : Fin m → Point) (hgrid : ∀ j, label j ∈ grid (N_of_Ld L d))
    (hrows : ∀ j k, j ≠ k → (label j).1 ≠ (label k).1)
    (hnew : ∀ j p, p ∈ P → (label j).1 ≠ p.1)
    (hcap : m + (P.card + Q.card) ≤ w) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    let blk := fun j => blockSites L d (label j)
    let u := P.card + Q.card
    Holes d (insert i (B ∪ (Y \ E))) P Prod.fst →
    Holes d (insert i (B ∪ (Y \ E))) Q Prod.snd →
    (∀ j, blk j ⊆ Y \ E) →
    (∑ rep : Picks blk, lossNorm CycleCircuit.standard d R B Y i (E ∪ selected rep)) /
      Fintype.card (Picks blk) ≤ 2 * (H.B/2) * alpha H^m * H.ξ^u ∧
    2 * (H.B/2) * alpha H^m * H.ξ^u ≤ 2 * (H.B/2) * alpha H^(m+u) := by
  intro B Y blk u hP hQ hsub
  have hd1 : 1 ≤ d := by omega
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hN := grid_nonempty hd1 hbig
  have hBY : Disjoint B Y := blockWindow_disjoint_old hd1 hN T w i
  have hiY : i ∉ Y := not_mem_oldRegion hd1 hN w i
  have hpw (j k : Fin m) (hne : j ≠ k) : Disjoint (blk j) (blk k) :=
    MaskAverage.blocks_disjoint fun e => hrows j k hne (congrArg Prod.fst e)
  have hpos (j : Fin m) : 0 < (blk j).card := MaskAverage.grid_block_pos hd1 hN (hgrid j)
  have hM (j : Fin m) : (blk j).card ≤ (side d)^2 := blockSites_card_le hd1 hN _
  have hleaf (C : Finset (Fin m)) :
      meanResidual L d B (Y \ (E ∪ C.biUnion blk)) i ≤
        H.B * (sites L * exp (-H.lam * w) + H.v ^ (u+C.card)) := by
    obtain ⟨P',hc,hp'⟩ := add_witnesses hP hiY hBY label hgrid hsub hrows hnew C
    have hq' : Holes d (insert i (B ∪ (Y \ (E ∪ C.biUnion blk)))) Q Prod.snd :=
      hQ.mono (insert_subset_insert i (union_subset_union Subset.rfl
        (sdiff_subset_sdiff Subset.rfl subset_union_left)))
    rw [hB,hr,hv,show u+C.card = P'.card + Q.card by unfold u; omega]
    exact whole_at hd1 hp hw hbig (not_mem_blockWindow hd1 hN T w i)
      (blockWindow_strip hd1 hN T w i) sdiff_subset hp' hq'
  obtain ⟨h₁,h₂⟩ := compare_picks hL (by omega : 2 ≤ d) hu B Y E blk
    hBY.symm hiY hsub hpw hpos hM hleaf hwin hcap
    (fun rep => E ∪ selected rep) (fun _ => Subset.rfl)
  have he (F : Finset (Site L)) : lossNorm CycleCircuit.standard d R B Y i F =
      meanResidual L d B (Y \ F) i / 2 := by
    rw [(lossNorm_eq CycleCircuit.standard_cyclic hL hd R hBY i F).2,
      CycleCircuit.standard_meanResidual]
  simp_rw [he]
  rw [← Finset.sum_div,div_right_comm]
  constructor
  · refine (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  · linarith only [h₂]

end
end Paper.Methods
