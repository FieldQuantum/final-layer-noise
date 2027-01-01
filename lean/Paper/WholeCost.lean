import Paper.WholeCostBound

/-! Future rows, deleted past rows and right-hand columns at an iteration leaf. -/
set_option autoImplicit false
namespace Paper.WholeCost
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete
noncomputable section

variable {L d w : ℕ} {D : Labels}

/-- All future rows and prescribed past rows can be used simultaneously. -/
theorem deleted_rows (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (i : Site L)
    (hgrid : D ⊆ grid (N_of_Ld L d))
    (hpast : ∀ p ∈ D, p.1 ∈ pastRows L d w (blockOf L d i).1)
    (hdist : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.1 ≠ b.1) :
    ∃ P : Labels, P.card = N_of_Ld L d - ((blockOf L d i).1 + 1) + D.card ∧
      Holes d (insert i (blockWindow T d w i ∪
        (oldRegion L d w (blockOf L d i).1 \ D.biUnion (blockSites L d)))) P Prod.fst := by
  let k := (blockOf L d i).1
  let F := (Ico (k+1) (N_of_Ld L d)).image (fun j => (j,0))
  have hf (p : Point) (hp : p ∈ F) : k < p.1 ∧ p.1 < N_of_Ld L d ∧ p.2 = 0 := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2, rfl⟩
  have hp (p : Point) (ha : p ∈ D) : p.1 < k := mem_range.mp (mem_filter.mp (hpast p ha)).1
  have hdis : Disjoint F D :=
    disjoint_left.mpr fun p ha hb => (hf p ha).1.asymm (hp p hb)
  have hF : F.card = N_of_Ld L d - (k+1) := by
    unfold F
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Ico]
  refine ⟨F ∪ D, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdis, hF]
  · exact union_subset (fun p ha => grid_mem.mpr ⟨(hf p ha).2.1, by
      rw [(hf p ha).2.2]
      exact hN⟩) hgrid
  · intro x hx hmem
    rcases mem_union.mp hmem with hfuture | hdeleted
    · have hforbid := future_disjoint hd hN T w i (hf _ hfuture).1 (blockOf L d x).2
      exact disjoint_left.mp hforbid (mem_filter.mpr ⟨mem_univ x, rfl⟩)
        (insert_subset_insert i (union_subset_union Subset.rfl sdiff_subset) hx)
    · have hblock : x ∈ blockSites L d (blockOf L d x) := mem_filter.mpr ⟨mem_univ x, rfl⟩
      have hrow : (blockOf L d x).1 ∈ outsideRows L d w k :=
        mem_union.mpr (Or.inl (hpast _ hdeleted))
      have hforbid := outsideRows_disjoint hd hN (blockWindow_strip hd hN T w i)
        hrow (blockOf L d x).2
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
theorem right_columns (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (i : Site L) {C : Finset (Site L)}
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1) :
    ∃ Q : Labels, Q.card = N_of_Ld L d - ((blockOf L d i).2 + 1) ∧
      Holes d (insert i (blockWindow T d w i ∪ C)) Q Prod.snd := by
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  let cols := Ico ((blockOf L d i).2 + 1) (N_of_Ld L d)
  refine ⟨cols.image (fun c => ((blockOf L d i).1,c)), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact Nat.card_Ico _ _
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact grid_mem.mpr ⟨hk, (mem_Ico.mp hj).2⟩
  · intro x hx hp
    obtain ⟨j, hj, he⟩ := mem_image.mp hp
    have hforbid := right_disjoint hd hN T w i (mem_Ico.mp hj).1
    exact disjoint_left.mp hforbid (mem_filter.mpr ⟨mem_univ x, he.symm⟩)
      (insert_subset_insert i (union_subset_union Subset.rfl hC) hx)
  · intro a ha b hb hne he
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j', _, rfl⟩ := mem_image.mp hb
    exact hne (Prod.ext rfl he)

/-- Count all permanent witnesses, without capping at the window or assuming
that the window is large enough to make the resulting estimate nontrivial. -/
theorem deleted_uncapped (hd : 1 ≤ d) (hp : PairEstimate d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) (T : Finset (Site L)) (i : Site L)
    (hgrid : D ⊆ grid (N_of_Ld L d))
    (hpast : ∀ p ∈ D, p.1 ∈ pastRows L d w (blockOf L d i).1)
    (hdist : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.1 ≠ b.1) :
    meanResidual L d (blockWindow T d w i)
      (oldRegion L d w (blockOf L d i).1 \ D.biUnion (blockSites L d)) i ≤
      bound d * (sites L * exp (-rate d*w) +
        discount ^ ((N_of_Ld L d - ((blockOf L d i).1 + 1)) +
          (N_of_Ld L d - ((blockOf L d i).2 + 1)) + D.card)) := by
  have hN := grid_nonempty hd hbig
  obtain ⟨P,hcardP,hP⟩ := deleted_rows hd hN T i hgrid hpast hdist
  obtain ⟨Q,hcardQ,hQ⟩ := right_columns hd hN T i
    (sdiff_subset (t := D.biUnion (blockSites L d)) (s := oldRegion L d w (blockOf L d i).1))
  refine (whole_at hd hp hw hbig (not_mem_blockWindow hd hN T w i)
    (blockWindow_strip hd hN T w i) sdiff_subset hP hQ).trans_eq ?_
  rw [hcardP, hcardQ, Nat.add_right_comm _ D.card]

theorem deleted_of_rate (hd : 1 ≤ d) (hp : PairEstimate d) {lam : ℝ}
    (hlam : lam ≤ rate d) : Deleted d (bound d) lam discount := by
  intro L w hw hbig _ T i D hgrid hpast hdist
  refine (deleted_uncapped hd hp hw hbig T i hgrid hpast hdist).trans ?_
  apply mul_le_mul_of_nonneg_left _ (bound_nonneg d)
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) ?_
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hlam) (Nat.cast_nonneg _)
  · exact pow_le_pow_of_le_one discount_pos.le discount_lt_one.le
      (Nat.add_le_add_right (min_le_right _ _) _)

/-- The exact whole-block input to the physical loss tree with the common
window exponent of the sliding and block estimates. -/
theorem deleted :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ B : ℝ, 0 ≤ B ∧
      Deleted d B (1/(4*(side d : ℝ))) (exp (-(1:ℝ)/3)) := by
  obtain ⟨d₀, hd₀, hall⟩ := pair_estimate
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by omega
  have hD : 0 < (side d : ℝ) := by exact_mod_cast side_pos hd1
  refine ⟨bound d, bound_nonneg d, deleted_of_rate hd1 (hall d hd) ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end
end Paper.WholeCost
