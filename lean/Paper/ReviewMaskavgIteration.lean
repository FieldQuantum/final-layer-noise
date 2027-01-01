import Paper.ReviewMaskavgCorner
import Paper.ReviewTensorlocalGeometry
import Paper.BlockIterationPhysical
import Paper.MaskAverageLaw

/-!
# S4. Permanent witnesses and marked blocks at every leaf
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section


open BandAudit Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.WholeCost Paper.SingleSiteConcrete Paper.BlockIteration

variable {L d w m : ℕ} {P : Parameters}

/-- The exact exponents from the two costs with both two-point rates one.
All choices precede the system size, window and mask. -/
theorem comparison_parameters (hd : 1 ≤ d) :
    ∃ P : Parameters, P.D = BandGeometry.side d ∧
      P.A = distanceCoefficient d + 16*exp 1 ∧ P.B = bound d ∧ P.lam = WholeCost.rate d ∧
      P.v = discount ∧ P.ξ = exp (-min (WholeCost.rate d / 2) (1/3)) ∧
      exp (-1) < P.r ∧ P.η < 1 ∧ P.ξ < alpha P ∧ alpha P < 1 ∧
      ∀ k : ℕ, 0 < k → k ≤ (BandGeometry.side d)^2 → P.η ≤ lossRate k P.r := by
  let ξ := max discount (exp (-WholeCost.rate d/2))
  have hl := rate_pos hd
  have hξ : ξ < 1 := max_lt discount_lt_one (exp_lt_one_iff.mpr (by linarith))
  let r := (1+ξ)/2
  have hxr : ξ < r := by unfold r; linarith
  have hr : r < 1 := by unfold r; linarith
  have he : ξ = exp (-min (WholeCost.rate d / 2) (1/3)) := by
    unfold ξ discount
    rw [neg_div,neg_div,max_comm]
    rcases le_total (WholeCost.rate d / 2) (1/3) with h|h
    · rw [min_eq_left h,max_eq_left (exp_le_exp.mpr (neg_le_neg h))]
    · rw [min_eq_right h,max_eq_right (exp_le_exp.mpr (neg_le_neg h))]
  have hr0 : 0 < r := (discount_pos.trans_le (le_max_left _ _)).trans hxr
  have hs := side_pos hd
  obtain ⟨η,hη,hη',hu⟩ := BlockDeletion.uniform_rate (pow_pos (show 0 < BandGeometry.side d from hs) 2)
    hr0 hr
  let P : Parameters := ⟨_,distanceCoefficient d + 16*exp 1,bound d,WholeCost.rate d,discount,ξ,η,r,
    hs,by unfold distanceCoefficient; positivity,bound_nonneg d,hl,discount_pos.le,
    le_max_left _ _,le_max_right _ _,hη,hη'.le,hxr,hr⟩
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,he,?_,hη',Methods.xi_lt_alpha P,(alpha_bounds P).2,hu⟩
  exact lt_trans (show exp (-1) < discount by unfold discount; rw [exp_lt_exp]; norm_num)
    ((le_max_left _ _).trans_lt hxr)

theorem window_absorb {n lam : ℝ} (hwin : n * exp (-lam/2*w) ≤ 1) :
    n * exp (-lam*w) ≤ exp (-lam/2*w) := by
  rw [mul_comm (-lam/2),exp_nat_mul]
  exact window_budget w hwin le_rfl

theorem s21a (hd : 1 ≤ d) (hp : UnreadPair d) (hw : 4*w ≤ L) (hbig : 12*BandGeometry.side d ≤ L)
    (hwin : sites L * exp (-WholeCost.rate d/2*w) ≤ 1) (T : Finset (Site L)) (i : Site L) :
    meanResidual L d (Sampler.retainedWindow T w i)
      (extendedWindow T d w i \ Sampler.retainedWindow T w i) i ≤
      (distanceCoefficient d + 16*exp 1) * exp (-WholeCost.rate d/2*w) := by
  exact (Methods.direct_sliding_at hd hp hw hbig T i).trans
    (mul_le_mul_of_nonneg_left (window_absorb hwin) (by unfold distanceCoefficient; positivity))



/-- Count any permanent family of row witnesses together with the new
whole deletions. No separation from the column witnesses is required. -/
theorem marked_rows {B Y E : Finset (Site L)} {i : Site L} {P₀ : Labels}
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hp : Holes d (insert i (B ∪ (Y \ E))) P₀ Prod.fst)
    (a : Fin m → Point) (ha : ∀ k, a k ∈ grid (N_of_Ld L d))
    (hs : ∀ k, blockSites L d (a k) ⊆ Y \ E)
    (hn : ∀ j k, j ≠ k → (a j).1 ≠ (a k).1)
    (hf : ∀ k, ∀ p ∈ P₀, (a k).1 ≠ p.1) (C : Finset (Fin m)) :
    let R := P₀ ∪ C.image a
    R.card = P₀.card + C.card ∧
      Holes d (insert i (B ∪ (Y \ (E ∪ C.biUnion (fun k => blockSites L d (a k)))))) R Prod.fst := by
  have hin : Function.Injective a := fun j k h => by
    by_contra he
    exact hn j k he (congrArg Prod.fst h)
  have hd : Disjoint P₀ (C.image a) := by
    refine disjoint_left.mpr fun p h₁ h₂ => ?_
    obtain ⟨k,_,rfl⟩ := mem_image.mp h₂
    exact hf k _ h₁ rfl
  refine ⟨by rw [card_union_of_disjoint hd,card_image_of_injective _ hin],?_,?_,?_⟩
  · exact union_subset hp.inside (image_subset_iff.mpr fun k _ => ha k)
  · intro x hx he
    rcases mem_union.mp he with h | h
    · refine hp.unread x (insert_subset_insert i
        (union_subset_union Subset.rfl (sdiff_subset_sdiff Subset.rfl subset_union_left)) hx) h
    obtain ⟨k,hk,hxk⟩ := mem_image.mp h
    have hb : x ∈ blockSites L d (a k) := mem_filter.mpr ⟨mem_univ _,hxk.symm⟩
    have hy := (mem_sdiff.mp (hs k hb)).1
    rw [← insert_union] at hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_insert.mp hx with rfl|hx
      · exact hiY hy
      · exact disjoint_left.mp hYB hy hx
    exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,hb⟩))
  · intro x hx y hy hne he
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hp.distinct x hx y hy hne he
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hf j _ hx he.symm
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hf j _ hy he
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      exact hn j k (fun h => hne (congrArg a h)) he



/-- Direct physical form of the induction claim for any prior mask E,
any row and column witness labels R and Q, and all extra labelled blocks. -/
theorem iterated (hd : 2 ≤ d) (hp : PairEstimate d)
    (hB : P.B = bound d) (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : ∀ k : ℕ, 0 < k → k ≤ (BandGeometry.side d)^2 → P.η ≤ lossRate k P.r)
    (T E : Finset (Site L)) (i : Site L) (R Q : Labels) (a : Fin m → Point)
    (hw : 4*w ≤ L) (hbig : 12*BandGeometry.side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hcap : m + (R.card + Q.card) ≤ w)
    (ha : ∀ k, a k ∈ grid (N_of_Ld L d))
    (hn : ∀ j k, j ≠ k → (a j).1 ≠ (a k).1)
    (hf : ∀ k, ∀ p ∈ R, (a k).1 ≠ p.1) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    let V := fun k => blockSites L d (a k)
    (∀ k, V k ⊆ Y \ E) →
    Holes d (insert i (B ∪ (Y \ E))) R Prod.fst →
    Holes d (insert i (B ∪ (Y \ E))) Q Prod.snd →
    (∑ rep : Picks V, meanResidual L d B (Y \ (E ∪ selected rep)) i) / Fintype.card (Picks V) ≤
      2 * P.B * (alpha P)^m * P.ξ^(R.card + Q.card) ∧
    2 * P.B * (alpha P)^m * P.ξ^(R.card + Q.card) ≤ 2 * P.B * (alpha P)^(m+(R.card + Q.card)) := by
  intro B Y V hs hr hq
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hYB := (blockWindow_disjoint_old hd1 hN T w i).symm
  have hi := not_mem_oldRegion hd1 hN w i
  refine compare_picks hL hd hu B Y E V hYB hi hs
    (fun j k h => MaskAverage.blocks_disjoint (fun he => hn j k h (congrArg Prod.fst he)))
    (fun k => MaskAverage.grid_block_pos hd1 hN (ha k))
    (fun k => blockSites_card_le hd1 hN _) ?_ hwin hcap _ (fun _ => Subset.rfl)
  intro C
  obtain ⟨hc,hr'⟩ := marked_rows hYB hi hr a ha hs hn hf C
  have hq' := hq.mono (insert_subset_insert i (union_subset_union Subset.rfl
    (sdiff_subset_sdiff Subset.rfl (show E ⊆ E ∪ C.biUnion V from subset_union_left))))
  rw [hB,hl,hv]
  refine (whole_at hd1 hp hw hbig (not_mem_blockWindow hd1 hN T w i)
    (blockWindow_strip hd1 hN T w i) sdiff_subset hr' hq').trans_eq ?_
  rw [hc,Nat.add_right_comm R.card C.card Q.card]



theorem certain_loss {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    maskWeight 1 S = if S = univ then 1 else 0 := by
  by_cases hs : S = univ
  · simp [hs,maskWeight]
  have h : (univ \ S).card ≠ 0 := by
    intro h
    exact hs (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)))
  simp [maskWeight,hs,zero_pow h]

theorem representative_mass {V : Type} [Fintype V] [DecidableEq V] (γ : ℝ) (B : Finset V)
    (x : ↥B) (b : Bool) :
    (∑ y : ↥B, ∑ S : Finset V, if y = x ∧ decide (y.val ∈ S) = b then maskWeight γ S else 0) /
      B.card = (if b then γ else 1-γ) / B.card := by
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · have h := BandFlags.maskWeight_flags γ (fun _ : Unit => x.val)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => b)
    simpa [BandFlags.flags,funext_iff] using congrArg (fun z : ℝ => z / B.card) h
  · intro y _ hy
    simp [hy]

/-- Instantiate the window and block estimates with the exact printed
rates, on the same physical circuit and with a single choice of constants. -/
theorem physical_comparison :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ P : Parameters,
      P.D = BandGeometry.side d ∧ P.lam = WholeCost.rate d ∧ P.v = discount ∧
      P.ξ = exp (-min (WholeCost.rate d / 2) (1/3)) ∧
      BandConsequences.Physical P d := by
  obtain ⟨ds,hs,hrow⟩ := Methods.direct_sliding_mean
  obtain ⟨db,_,hp⟩ := pair_estimate
  refine ⟨max ds db,hs.trans (le_max_left _ _),?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨P,hD,hA,hB,hl,hv,hξ,_,_,_,_,hu⟩ := comparison_parameters hd1
  refine ⟨P,hD,hl,hv,hξ,?_⟩
  intro L w γ _ hw hg hg' hbig hwin
  rw [hD] at hbig
  have hbig' : 12*BandGeometry.side d ≤ L := by exact_mod_cast hbig
  have hdel : Deleted d P.B P.lam P.v := by
    rw [hB,hl,hv]
    exact deleted_of_rate hd1 (hp d (by omega)) le_rfl
  refine BandAssembly.assemble hd1 hD hbig' _ _ _
    (BandChain.decomposition hd1 (grid_nonempty hd1 hbig') w hg hg') ?_
    (fun i => MaskAverage.block_error_trials P (by omega : 2 ≤ d) hg hg' hu i hw hbig' hwin hdel)
  rw [hA,hl]
  exact hrow d (by omega) L w γ hw hbig' hg hg'


end
end Paper.ReviewMaskavg
