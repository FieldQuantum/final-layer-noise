import Paper.Seeded.BandReserve
import Paper.Seeded.BandScale
import Paper.Seeded.BandSplit

/-!
# Single-site losses in the block-order comparison

Apply the representative coupling to *all* complete rows above the
physical strip. Neither the number of complete rows nor the number of
successful trials is assumed positive. No conditional probability is
formed by dividing by a possibly zero pattern weight.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandMask

open Finset Real FinalLayer Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.SingleSiteConcrete
open Paper.Seeded.BandGeometry Paper.Seeded.BandColumns Paper.Seeded.BandReserve Paper.Seeded.BandScale
open Paper.Seeded.BandAggregate Paper.Seeded.BandSum

noncomputable section
variable {d L w : ℕ} {γ : ℝ} {i : Site L}

/-- Every leaf of the coupling is a subprobability mixture of full-block
deletions. Its exponent retains the two deterministic corner coordinates. -/
private theorem mixture (pair : PairBound d) (hd : 1 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) {B : Finset (Site L)} (hB : B ⊆ blockPrefix d w i)
    (s : ℕ) (K : Finset (Finset (Fin (pastCount d w i) × Fin (N_of_Ld L d))))
    (wt : Finset (Fin (pastCount d w i) × Fin (N_of_Ld L d)) → ℝ)
    (hn : ∀ C ∈ K, 0 ≤ wt C) (hm : ∑ C ∈ K, wt C ≤ 1)
    (hs : ∀ C ∈ K, C.card = s ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≠ b.1) :
    (∑ C ∈ K, wt C * meanResidual L d B
      (earlier d w (bandRow d i) \ selected L d _ C) i) ≤
      amplitude d * ((↑(L*L):ℝ)^2 * exp (-(lam d)*w) +
        v^(futureCount d i + rightCount d i + s)) := by
  have hv := v_pos
  have ha := amplitude_pos d
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) hm)
  rw [sum_mul]
  apply sum_le_sum
  intro C hc
  refine mul_le_mul_of_nonneg_left ?_ (hn C hc)
  rw [← (hs C hc).1]
  exact whole_bound pair hd hL hw hB C (hs C hc).2

/-- Uniform over the exterior mask. The row count in the coupling is the
actual number of complete past rows for i, with no lower-half restriction. -/
theorem given_past_bound (pair : PairBound d) (hd : 2 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (R : Parameters d)
    {B : Finset (Site L)} (hB : B ⊆ blockPrefix d w i) :
    (∑ S ∈ (earlier d w (bandRow d i)).powerset,
      maskWeightOn (earlier d w (bandRow d i)) γ S *
        meanResidual L d B (earlier d w (bandRow d i) \ S) i) ≤
      majorant (amplitude d) (rate R) (corner R) γ d w i := by
  have hd1 : 1 ≤ d := by omega
  have hN := blocks_pos hd1 hL
  have hL2 : 2 ≤ L := by have := D_pos hd1; omega
  let blk : Fin (pastCount d w i) → Fin (N_of_Ld L d) → Finset (Site L) :=
    fun r c => blockSites L d (r,c)
  have hpw : ∀ a b c e, (a,b) ≠ (c,e) → Disjoint (blk a b) (blk c e) := by
    intro a b c e hn
    refine disjoint_left.mpr fun j hj hj' => ?_
    have he := (mem_filter.mp hj).2.symm.trans (mem_filter.mp hj').2
    exact hn (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
  have hc : ∀ r c, 0 < (blk r c).card ∧ (blk r c).card ≤ blockCap d := by
    intro r c
    have hr := (r.isLt.trans_le (pastCount_le hd1 hN w i)).trans (bandRow_lt hd1 hN i)
    obtain ⟨hlo,hhi⟩ := blockSites_card_bounds (v:=(r,c)) hd1 hN (grid_mem.mpr ⟨hr,c.isLt⟩)
    have hk := K_of_d_pos hd1
    exact ⟨lt_of_lt_of_le (by positivity) hlo,hhi⟩
  obtain ⟨F,step,leaves,tr⟩ := lower_half_mask_coupling (w:=w) hL2 hd hg hg' B _
    ((disjoint_earlier_blockPrefix hd1 hN w i).mono_right hB)
    (self_notMem_earlier hd1 hN w i) blk
    (fun r c => past_block_subset hd1 hN r.isLt c)
    hpw (fun r c => (hc r c).1) (fun r c => (hc r c).2)
  refine tr.trans (average hd1 hL hw hg hg' (amplitude_pos d).le R i _ ?_)
  intro k hk
  refine BandTail.iterate_offset R (amplitude_pos d).le (by positivity)
    (lam_pos hd1) (min_le_right k w) (F k) ?_ (step k hk)
  intro s hs
  obtain ⟨K,wt,hn,hm,hc',he⟩ := leaves k hk s hs
  rw [he]
  exact mixture pair hd1 hL hw hB s K wt hn hm hc'

/-- The unconditional prediction bound for a single target. -/
theorem block_bound (pair : PairBound d) (hd : 2 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (R : Parameters d) (i : Site L) :
    (∑ S, maskWeight γ S * blockMean L d w i S) ≤
      majorant (amplitude d) (rate R) (corner R) γ d w i := by
  have hd1 : 1 ≤ d := by omega
  exact BandSplit.split_bound hd1 (blocks_pos hd1 hL) hg hg'
    (fun _ hB => given_past_bound pair hd hL hw hg hg' R hB)

end
end Paper.Seeded.BandMask
