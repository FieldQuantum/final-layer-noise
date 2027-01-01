import Paper.GroupAssemblyUniform
import Paper.GroupAssemblyIteration
import Paper.GroupChainDefs
import Paper.GroupCostDefs
import Paper.GroupOrderGeometry

/-!
# Bernoulli averaging for the physical block-order comparison

The auxiliary grid runs over the complete past rows in the old region.
The future and right-hand witnesses are charged first. Only the unused
part of the cap can be spent on one erased representative per successful
past row. The sampler's retained set and physical conditional laws are
unchanged throughout the comparison.
-/

set_option autoImplicit false

namespace Paper.GroupAssembly

open Finset Real BandAudit
open FinalLayer hiding side
open Paper.Circuit Paper.GroupOrder Paper.BandClosure
open Paper.SingleSiteConcrete (chosenBlocks chosenBlocks_distinct_rows)
open Paper.BlockIteration (envelope envelope_tree)
open Paper.DepthGeometry (Cyclic)
open Paper.CycleCircuit Paper.GroupChain

noncomputable section

variable {L d N D w k m : ℕ} {γ : ℝ} {σ : ℕ → Fin 4} {G : Partition L N D}

/-- Row indices for the Bernoulli experiment enumerate only complete old
block rows. Columns are the original zero-based grid columns. -/
def pastLabel (G : Partition L N D) (w k : ℕ)
    (p : Fin (pastRows G w k).card × Fin N) : Point :=
  ((pastRows G w k).orderEmbOfFin rfl p.1, p.2.val)

theorem pastLabel_row (p : Fin (pastRows G w k).card × Fin N) :
    (pastLabel G w k p).1 ∈ pastRows G w k :=
  orderEmbOfFin_mem _ _ _

theorem pastLabel_grid (hk : k < N)
    (p : Fin (pastRows G w k).card × Fin N) :
    pastLabel G w k p ∈ grid N :=
  grid_mem.mpr ⟨(mem_range.mp (mem_filter.mp (pastLabel_row p)).1).trans hk, p.2.isLt⟩

theorem pastLabel_injective (G : Partition L N D) (w k : ℕ) : Function.Injective (pastLabel G w k) := by
  intro p q h
  exact Prod.ext ((orderEmbOfFin (pastRows G w k) rfl).injective (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h))

theorem blocks_disjoint {p q : Point} (h : p ≠ q) :
    Disjoint (blockSites G p) (blockSites G q) :=
  disjoint_left.mpr fun _ hp hq => h ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

theorem grid_block_pos (G : Partition L N D)
    {p : Point} (hp : p ∈ grid N) : 0 < (blockSites G p).card := by
  exact (blockSites_card_bounds G hp).1

/-- Once the exterior mask is fixed, the remaining mask can only affect
the retained part of the old region. The lost target contributes zero. -/
theorem target_exterior (G : Partition L N D) (i : Site L)
    (R S : Finset (Site L)) (hR : R ⊆ univ \ oldRegion G w (blockOf G i).1)
    (hS : S ⊆ oldRegion G w (blockOf G i).1) :
    (if i ∈ univ \ (R ∪ S) then
      meanResidual σ L d (blockWindow (univ \ (R ∪ S)) G w i)
        ((univ \ (R ∪ S)) ∩ oldRegion G w (blockOf G i).1) i
    else 0) ≤
      meanResidual σ L d (blockWindow (univ \ R) G w i)
        (oldRegion G w (blockOf G i).1 \ S) i := by
  let Y := oldRegion G w (blockOf G i).1
  have hwin : blockWindow (univ \ (R ∪ S)) G w i = blockWindow (univ \ R) G w i := by
    refine blockWindow_congr G fun x hx => ?_
    have hxs : x ∉ S := fun hs => hx (hS hs)
    simp only [mem_sdiff, mem_union, hxs, or_false]
  have hy : (univ \ (R ∪ S)) ∩ Y = Y \ S := by
    ext x
    by_cases hx : x ∈ Y
    · have hxr : x ∉ R := fun hr => (mem_sdiff.mp (hR hr)).2 hx
      simp [hx, hxr]
    · simp [hx]
  split
  · rw [hwin, hy]
  · exact MeasureTheory.integral_nonneg fun _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- Every leaf of a comparison on the selected family deletes whole blocks
in different actual past rows. This applies to every subset of the family. -/
theorem iteration_of_deleted (P : Parameters) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hleaf : GroupCost.Deleted σ G d P.B P.lam P.v)
    (T : Finset (Site L)) (i : Site L) (label : Fin m → Point)
    (hgrid : ∀ j, label j ∈ grid N)
    (hpast : ∀ j, (label j).1 ∈ pastRows G w (blockOf G i).1)
    (hrows : ∀ j k, j ≠ k → (label j).1 ≠ (label k).1) :
    symBlockErr σ L d (blockWindow T G w i) (oldRegion G w (blockOf G i).1)
      i (fun j => blockSites G (label j)) m 0 ≤
      envelope P (sites L * exp (-P.lam*w)) m
        (min w ((N - ((blockOf G i).1 + 1)) +
          (N - ((blockOf G i).2 + 1)))) := by
  have hL : 2 ≤ L := by have := G.positive; omega
  have hinj : Function.Injective label := by
    intro j k he
    by_contra hne
    exact hrows j k hne (congrArg Prod.fst he)
  refine symBlockErr_le hσ hL hd hu _ _ _
    (blockWindow_disjoint_old G T w i).symm (not_mem_oldRegion G w i)
    (fun j => past_block_subset G (hpast j) (label j).2)
    (fun j k hne => blocks_disjoint (hinj.ne hne))
    (fun j => grid_block_pos G (hgrid j))
    (fun j => blockSites_card_le G (label j)) ?_
  intro C
  have hg : C.image label ⊆ grid N := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact hgrid j
  have hp : ∀ p ∈ C.image label, p.1 ∈ pastRows G w (blockOf G i).1 := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact hpast j
  have hr : ∀ p ∈ C.image label, ∀ q ∈ C.image label, p ≠ q → p.1 ≠ q.1 := by
    intro p hp q hq hne
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hq
    exact hrows j k (fun he => hne (congrArg label he))
  have h := hleaf w hw hbig hwin T i (C.image label) hg hp hr
  rwa [image_biUnion, card_image_of_injective _ hinj] at h

/-- The iid comparison and the deletion tree for the same scalar statistic.
The mask average is taken before the cap expectation and includes both
endpoint rates, as well as the cases of zero past rows and zero spare cap. -/
theorem block_error_trials (P : Parameters) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hu : ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r)
    (i : Site L) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hleaf : GroupCost.Deleted σ G d P.B P.lam P.v) :
    let f := N - ((blockOf G i).1 + 1)
    let t := N - ((blockOf G i).2 + 1)
    let b := pastCount G w f
    ∃ x : ℕ → ℝ, blockCost σ G d w γ i ≤ trials (1-(1-γ)^N) b x ∧
      ∀ k ≤ b, ∃ j u, j+u = min w (f+t+k) ∧
        LossTree P.B (sites L * exp (-P.lam*w)) P.v P.η P.r j u (x k) := by
  intro f t b
  let u := min w (f+t)
  let cap := w-u
  let W := sites L * exp (-P.lam*w)
  let x := fun k => envelope P W (min k cap) u
  refine ⟨x, ?_, ?_⟩
  · let r := (blockOf G i).1
    have hr : r < N := (grid_mem.mp (blockOf_in_grid G i)).1
    have hb : b = (pastRows G w r).card := by
      change (pastRows G w (N - (f + 1))).card = _
      have hf : f = N - (r+1) := rfl
      rw [show N - (f + 1) = r by omega]
    let label := pastLabel G w r
    let blk := fun p => blockSites G (label p)
    let Y := oldRegion G w r
    let B := fun R => blockWindow (univ \ R) G w i
    have hgrid : ∀ p, label p ∈ grid N := pastLabel_grid hr
    have hsub : ∀ p, blk p ⊆ Y :=
      fun p => past_block_subset G (pastLabel_row p) p.2.val
    have hpw : ∀ p q, p ≠ q → Disjoint (blk p) (blk q) :=
      fun _ _ hne => blocks_disjoint ((pastLabel_injective G w r).ne hne)
    have hpos : ∀ p, 0 < (blk p).card := fun p => grid_block_pos G (hgrid p)
    rw [hb]
    unfold blockCost
    refine trials_of_selected (σ := σ) (d := d) hγ0 hγ1 cap Y B i blk hsub hpw hpos _ x
      (fun R hR S hS => target_exterior G i R S hR hS) ?_
    intro R _ pat
    let pick := chosenBlocks cap pat
    refine iteration_of_deleted P hσ hd hu hw hbig hwin hleaf (univ \ R) i
      (fun j => label (pick j)) (fun j => hgrid (pick j))
      (fun j => pastLabel_row (pick j)) ?_
    intro j k hne
    exact (orderEmbOfFin (pastRows G w r) rfl).injective.ne
      (chosenBlocks_distinct_rows cap pat hne)
  · intro k _
    refine ⟨min k cap, u, ?_, envelope_tree P W _ _⟩
    unfold cap u
    omega

end
end Paper.GroupAssembly
