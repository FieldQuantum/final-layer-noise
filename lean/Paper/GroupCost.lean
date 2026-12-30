import Paper.GroupCostBound
import Paper.GroupCostSliding

/-! S11 grouped costs. At a leaf of the loss comparison we use the
permanent witnesses from future rows, selected deleted past rows,
and later columns in the current band. -/
set_option autoImplicit false
namespace Paper.GroupCost
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.GroupOrder Paper.BandClosure Paper.CycleCircuit
noncomputable section

variable {L N D d w : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D} {E : Labels}

/-- All future rows and prescribed past rows can be used simultaneously. -/
theorem deleted_rows (G : Partition L N D)
    (T : Finset (Site L)) (i : Site L)
    (hgrid : E ⊆ grid N)
    (hpast : ∀ p ∈ E, p.1 ∈ pastRows G w (blockOf G i).1)
    (hdist : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → a.1 ≠ b.1) :
    ∃ P : Labels, P.card = N - ((blockOf G i).1 + 1) + E.card ∧
      Holes G (insert i (blockWindow T G w i ∪
        (oldRegion G w (blockOf G i).1 \ E.biUnion (blockSites G)))) P Prod.fst := by
  let k := (blockOf G i).1
  let F := (Ico (k+1) N).image (fun j => (j,0))
  have hf (p : Point) (hp : p ∈ F) : k < p.1 ∧ p.1 < N ∧ p.2 = 0 := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2, rfl⟩
  have hp (p : Point) (ha : p ∈ E) : p.1 < k := mem_range.mp (mem_filter.mp (hpast p ha)).1
  have hdis : Disjoint F E :=
    disjoint_left.mpr fun p ha hb => (hf p ha).1.asymm (hp p hb)
  have hF : F.card = N - (k+1) := by
    unfold F
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Ico]
  refine ⟨F ∪ E, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdis, hF]
  · exact union_subset (fun p ha => grid_mem.mpr ⟨(hf p ha).2.1, by
      rw [(hf p ha).2.2]
      exact (Nat.zero_le _).trans_lt (hf p ha).2.1⟩) hgrid
  · intro x hx hmem
    rcases mem_union.mp hmem with hfuture | hdeleted
    · have hforbid := future_disjoint G T w i (hf _ hfuture).1 (blockOf G x).2
      exact disjoint_left.mp hforbid (mem_filter.mpr ⟨mem_univ x, rfl⟩)
        (insert_subset_insert i (union_subset_union Subset.rfl sdiff_subset) hx)
    · have hblock : x ∈ blockSites G (blockOf G x) := mem_filter.mpr ⟨mem_univ x, rfl⟩
      have hrow : (blockOf G x).1 ∈ outsideRows G w k :=
        mem_union.mpr (Or.inl (hpast _ hdeleted))
      have hforbid := outsideRows_disjoint G (blockWindow_strip G T w i)
        hrow (blockOf G x).2
      rw [← insert_union] at hx
      have hx' := (mem_union.mp hx).resolve_left (disjoint_left.mp hforbid hblock)
      exact (mem_sdiff.mp hx').2 (mem_biUnion.mpr ⟨_, hdeleted, hblock⟩)
  · intro a ha b hb hab he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hab (Prod.ext he ((hf _ ha).2.2.trans (hf _ hb).2.2.symm))
    · exact (hf _ ha).1.asymm (he.symm ▸ hp _ hb)
    · exact (hf _ hb).1.asymm (he ▸ hp _ ha)
    · exact hdist a ha b hb hab he

/-- All strictly later columns in the target band remain unread. -/
theorem right_columns (G : Partition L N D)
    (T : Finset (Site L)) (i : Site L) {C : Finset (Site L)}
    (hC : C ⊆ oldRegion G w (blockOf G i).1) :
    ∃ Q : Labels, Q.card = N - ((blockOf G i).2 + 1) ∧
      Holes G (insert i (blockWindow T G w i ∪ C)) Q Prod.snd := by
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  let cols := Ico ((blockOf G i).2 + 1) N
  refine ⟨cols.image (fun c => ((blockOf G i).1,c)), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact Nat.card_Ico _ _
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact grid_mem.mpr ⟨hk, (mem_Ico.mp hj).2⟩
  · intro x hx hp
    obtain ⟨j, hj, he⟩ := mem_image.mp hp
    have hforbid := right_disjoint G T w i (mem_Ico.mp hj).1
    exact disjoint_left.mp hforbid (mem_filter.mpr ⟨mem_univ x, he.symm⟩)
      (insert_subset_insert i (union_subset_union Subset.rfl hC) hx)
  · intro a ha b hb hne he
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j', _, rfl⟩ := mem_image.mp hb
    exact hne (Prod.ext rfl he)

/-- Count all permanent witnesses, without capping at the window or assuming
that the window is large enough to make the resulting estimate nontrivial. -/
theorem deleted_uncapped (hp : PairEstimate σ G d)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (T : Finset (Site L)) (i : Site L)
    (hgrid : E ⊆ grid N)
    (hpast : ∀ p ∈ E, p.1 ∈ pastRows G w (blockOf G i).1)
    (hdist : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → a.1 ≠ b.1) :
    meanResidual σ L d (blockWindow T G w i)
      (oldRegion G w (blockOf G i).1 \ E.biUnion (blockSites G)) i ≤
      bound D * (sites L * exp (-rate D*w) +
        discount ^ ((N - ((blockOf G i).1 + 1)) +
          (N - ((blockOf G i).2 + 1)) + E.card)) := by
  obtain ⟨P,hcardP,hP⟩ := deleted_rows G T i hgrid hpast hdist
  obtain ⟨Q,hcardQ,hQ⟩ := right_columns G T i
    (sdiff_subset (t := E.biUnion (blockSites G)) (s := oldRegion G w (blockOf G i).1))
  refine (whole_at hp hw hbig (not_mem_blockWindow G T w i)
    (blockWindow_strip G T w i) sdiff_subset hP hQ).trans_eq ?_
  rw [hcardP, hcardQ, Nat.add_right_comm _ E.card]

theorem deleted_of_rate (hp : PairEstimate σ G d) {lam : ℝ}
    (hlam : lam ≤ rate D) : Deleted σ G d (bound D) lam discount := by
  intro w hw hbig _ T i E hgrid hpast hdist
  refine (deleted_uncapped hp hw hbig T i hgrid hpast hdist).trans ?_
  apply mul_le_mul_of_nonneg_left _ (bound_nonneg D)
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) ?_
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hlam) (Nat.cast_nonneg _)
  · exact pow_le_pow_of_le_one discount_pos.le discount_lt_one.le
      (Nat.add_le_add_right (min_le_right _ _) _)

end
end Paper.GroupCost
