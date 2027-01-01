import Paper.WholeCostPair
import Paper.WholeCostReserve
import Paper.SlidingCostDefs

/-!
# Summing the reveals of arbitrary surviving old sites

Every batch starts from the physical Born distribution, with the already
revealed sites among the known coordinates. The reserved witnesses are tested
against the measured set including *both* endpoints, hence against every
intermediate conditioning set that arises from the batch.
-/

set_option autoImplicit false
namespace Paper.WholeCost

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.SlidingCost

noncomputable section

variable {L d w : ℕ} {B C X Y : Finset (Site L)} {i : Site L}
  {P Q : Labels} {R : Finset ℕ}

/-- One fixed block in each complete row, even in future rows where it will
never need to be revealed. -/
def reserve (L d j : ℕ) : Finset (Site L) := blockSites L d (j,0)

theorem reserve_holes (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hR : R ⊆ outsideRows L d w (blockOf L d i).1)
    (hRY : Disjoint (R.biUnion (reserve L d)) Y) :
    ∃ A : Labels, A.card = R.card ∧ Holes d (insert i (B ∪ Y)) A Prod.fst := by
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  refine ⟨R.image (fun j => (j,0)), card_image_of_injective _ (fun _ _ h =>
    (Prod.mk.inj h).1), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    refine grid_mem.mpr ⟨?_, hN⟩
    rcases mem_union.mp (hR hj) with hp | hf
    · exact (mem_range.mp (mem_filter.mp hp).1).trans hk
    · exact (mem_Ico.mp hf).2
  · intro x hx hp
    obtain ⟨j, hj, he⟩ := mem_image.mp hp
    have hblock : x ∈ blockSites L d (j,0) := mem_filter.mpr ⟨mem_univ _, he.symm⟩
    have hn := disjoint_left.mp (outsideRows_disjoint hd hN hB (hR hj) 0) hblock
    rw [← insert_union] at hx
    exact disjoint_left.mp hRY (mem_biUnion.mpr ⟨j, hj, hblock⟩)
      ((mem_union.mp hx).resolve_left hn)
  · intro a ha b hb hne he
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp hb
    exact hne (Prod.ext he rfl)

/-- The cost from X to Y, with all known sites fixed. The permanent
row and column witnesses may overlap the remaining reserves. -/
theorem batch (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hp : PairEstimate d)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ C)) Q Prod.snd)
    (hR : R ⊆ outsideRows L d w (blockOf L d i).1)
    (hXY : X ⊆ Y) (hYC : Y ⊆ C) (hRY : Disjoint (R.biUnion (reserve L d)) Y) :
    meanResidual L d B Y i ≤ meanResidual L d B X i +
      ((Y \ X).card : ℝ) * (distance L d w +
        16 * exp 1 * discount^(P.card + Q.card) * discount^R.card) := by
  obtain ⟨A, hcard, hA⟩ := reserve_holes hd hN hB hR hRY
  have hBY : Disjoint B Y := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge (hB x (mem_insert_of_mem hx)).1 (mem_filter.mp (hC (hYC hy))).2
  have hiY : i ∉ Y := fun hy => not_mem_oldRegion hd hN w i (hC (hYC hy))
  have hiX : i ∉ B ∪ X := fun h => (mem_union.mp h).elim hi (fun hx => hiY (hXY hx))
  have hdiff : Disjoint B (Y \ X) := hBY.mono_right sdiff_subset
  have hsum := meanResidual_union_le_add (d := d) i (hBY.mono_right hXY) hdiff
    Finset.disjoint_sdiff
  rw [union_sdiff_of_subset hXY] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  apply meanResidual_le_card_mul (disjoint_union_left.mpr ⟨hdiff, Finset.disjoint_sdiff⟩)
    hiX (fun h => hiY (mem_sdiff.mp h).1)
  intro S a b ha hb hS
  rw [union_assoc, union_sdiff_of_subset hXY] at hS
  have hsub := hS.trans (insert_subset_insert i (union_subset_union Subset.rfl hYC))
  have hgap : w+1 ≤ natDist a.val.1.val b.val.1.val := by
    rw [ha]
    exact oldRegion_gap hd hN (hC (hYC (mem_sdiff.mp hb).1))
  rw [← hcard]
  exact hp L w hN S a b P Q A hgap (hP.mono hsub) (hQ.mono hsub) (hA.mono hS)

/-- Sum the costs of every batch, retaining the exact number of charged
sites in the distance term and a uniform geometric sum for the reserves. -/
theorem sum_reveals (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hp : PairEstimate d)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual L d B C i ≤ (C.card : ℝ) * distance L d w +
      16 * exp 1 * discount^(P.card + Q.card) *
        ((C.card : ℝ) * discount^(outsideRows L d w (blockOf L d i).1).card +
          (side d : ℝ)^2 / (1-discount)) := by
  have hv := discount_pos
  refine reserve_telescope _ (reserve L d) C (fun Y => meanResidual L d B Y i)
    (by positivity) hv.le discount_lt_one (sq_nonneg _) ?_
    (meanResidual_empty _ _ _ _) ?_
  · intro j _
    exact_mod_cast blockSites_card_le hd hN (j,0)
  · intro R hR X Y hXY hYC hRY
    exact batch hd hN hp hi hB hC hP hQ hR hXY hYC hRY

end
end Paper.WholeCost
