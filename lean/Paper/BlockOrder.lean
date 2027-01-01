import Paper.BandGeometry

/-!
# Two physical orders on the coarse grid (SM S2, S4)

We rank *sites*, including lost sites, by block row, block column and finally
physical row-major index. A mask is applied by intersection afterwards.
The keys use the actual, possibly unequal, intervals of `CoarseGrid.blockOf`.
This gives one global order independent of outcomes, gates and losses.
-/

set_option autoImplicit false

namespace Paper.BlockOrder
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.Sampler
noncomputable section

variable {L d w k : ℕ}

/-- Lexicographic priority of a site in the first chain rule of SM S2. -/
def blockKey (d : ℕ) (x : Site L) : ℕ ×ₗ ℕ ×ₗ Fin (L * L) :=
  toLex ((blockOf L d x).1, toLex ((blockOf L d x).2, (rowMajor L).symm x))

theorem blockKey_injective (L d : ℕ) : Function.Injective (blockKey (L := L) d) := by
  intro x y he
  exact (rowMajor L).symm.injective
    (Prod.mk.inj (toLex.injective (Prod.mk.inj (toLex.injective he)).2)).2

/-- Dense zero-based index, even when successive blocks have unequal sizes. -/
def blockRank (d : ℕ) (i : Site L) : Fin (L * L) :=
  ⟨(univ.filter fun x => blockKey d x < blockKey d i).card, by
    have hi : i ∉ (univ.filter fun x => blockKey d x < blockKey d i) := by simp
    simpa only [Fintype.card_congr (rowMajor L).symm, Fintype.card_fin] using
      card_lt_univ_of_not_mem hi⟩

theorem blockRank_lt {x i : Site L} (hlt : blockKey d x < blockKey d i) :
    blockRank d x < blockRank d i := by
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  refine ssubset_def.mpr ⟨fun _ h => mem_filter.mpr
    ⟨mem_univ _, lt_trans (mem_filter.mp h).2 hlt⟩, ?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x, hlt⟩))).2

theorem blockRank_bijective (L d : ℕ) : Function.Bijective (blockRank (L := L) d) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, Fintype.card_congr (rowMajor L).symm⟩
  intro x y h
  rcases lt_trichotomy (blockKey d x) (blockKey d y) with hlt | heq | hgt
  · exact ((blockRank_lt hlt).ne h).elim
  · exact blockKey_injective L d heq
  · exact ((blockRank_lt hgt).ne h.symm).elim

/-- The global enumeration in block order. -/
def blockMajor (L d : ℕ) : Fin (L * L) ≃ Site L :=
  (Equiv.ofBijective (blockRank d) (blockRank_bijective L d)).symm

/-- All earlier sites in block order, prior to restricting to a mask. -/
def blockPast (d : ℕ) (i : Site L) : Finset (Site L) :=
  univ.filter fun x => (blockMajor L d).symm x < (blockMajor L d).symm i

theorem not_mem_blockPast (d : ℕ) (i : Site L) : i ∉ blockPast d i := by simp [blockPast]

/-- The rank comparison reads off whole earlier bands, then whole blocks to
the left, then only the row-major prefix inside the target block. -/
theorem mem_blockPast {x i : Site L} :
    x ∈ blockPast d i ↔
      (blockOf L d x).1 < (blockOf L d i).1 ∨
      (blockOf L d x).1 = (blockOf L d i).1 ∧
        ((blockOf L d x).2 < (blockOf L d i).2 ∨
        (blockOf L d x).2 = (blockOf L d i).2 ∧ x ∈ pastOf i) := by
  have hlt : blockRank d x < blockRank d i ↔ blockKey d x < blockKey d i := by
    refine ⟨fun h => ?_, blockRank_lt⟩
    rcases lt_trichotomy (blockKey d x) (blockKey d i) with hl | he | hg
    · exact hl
    · exact (h.ne (congrArg (blockRank d) (blockKey_injective L d he))).elim
    · exact (not_lt_of_ge (blockRank_lt hg).le h).elim
  simp only [blockPast, mem_filter, mem_univ, true_and]
  change blockRank d x < blockRank d i ↔ _
  simp only [hlt, blockKey, Prod.Lex.toLex_lt_toLex, pastOf, mem_filter, mem_univ, true_and]

/-- Retained sites of the target block row. -/
def band (T : Finset (Site L)) (d k : ℕ) : Finset (Site L) :=
  T.filter fun x => (blockOf L d x).1 = k

/-- Retained sites of all preceding block rows. -/
def history (T : Finset (Site L)) (d k : ℕ) : Finset (Site L) :=
  T.filter fun x => (blockOf L d x).1 < k

/-- Fixed last `w` physical rows before the band, truncated at the top. -/
def fixedWindow (T : Finset (Site L)) (d w k : ℕ) : Finset (Site L) :=
  T.filter fun x => rowStart L d k - w ≤ x.1.val ∧ x.1.val < rowStart L d k

/-- All sites above the clipped window, including eventual losses. -/
def oldRegion (L d w k : ℕ) : Finset (Site L) :=
  univ.filter fun x => x.1.val < rowStart L d k - w

/-- The common conditioning sites for the block comparison at `i`. -/
def blockWindow (T : Finset (Site L)) (d w : ℕ) (i : Site L) : Finset (Site L) :=
  fixedWindow T d w (blockOf L d i).1 ∪
    (band T d (blockOf L d i).1 ∩ blockPast d i)

theorem history_succ (T : Finset (Site L)) (d k : ℕ) :
    history T d (k + 1) = history T d k ∪ band T d k := by
  ext x
  simp only [history, band, mem_filter, mem_union, ← and_or_left]
  exact and_congr_right fun _ => by omega

theorem row_lt_start_iff (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (x : Site L) (k : ℕ) :
    x.1.val < rowStart L d k ↔ (blockOf L d x).1 < k := by
  have hx := site_row_interval hd hN x
  constructor
  · intro h
    by_contra! hge
    exact not_le_of_gt h ((rowStart_mono hge).trans hx.1)
  · exact fun h => hx.2.trans_le (rowStart_mono (Nat.succ_le_of_lt h))

theorem history_split (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w k : ℕ) :
    history T d k = fixedWindow T d w k ∪ (T ∩ oldRegion L d w k) := by
  ext x
  simp only [history, fixedWindow, oldRegion, mem_filter, mem_union, mem_inter,
    mem_univ, true_and, ← row_lt_start_iff hd hN, ← and_or_left]
  exact and_congr_right fun _ => by omega

theorem fixedWindow_subset_history (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w k : ℕ) :
    fixedWindow T d w k ⊆ history T d k := by
  rw [history_split hd hN T w k]
  exact subset_union_left

theorem extendedWindow_split (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    extendedWindow T d w i = fixedWindow T d w (blockOf L d i).1 ∪
      (band T d (blockOf L d i).1 ∩ pastOf i) := by
  rw [extendedWindow_eq_union hd hN T w i]
  ext x
  simp only [band, fixedWindow, mem_filter, mem_inter, mem_union]
  tauto

theorem blockWindow_strip (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ x ∈ insert i (blockWindow T d w i),
      rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1) := by
  intro x hx
  have hi := site_row_interval hd hN i
  rcases mem_insert.mp hx with rfl | h
  · exact ⟨(Nat.sub_le _ _).trans hi.1, hi.2⟩
  rcases mem_union.mp h with hf | hb
  · have hr := (mem_filter.mp hf).2
    exact ⟨hr.1, hr.2.trans (hi.1.trans_lt hi.2)⟩
  · have hr := site_row_interval hd hN x
    rw [(mem_filter.mp (mem_inter.mp hb).1).2] at hr
    exact ⟨(Nat.sub_le _ _).trans hr.1, hr.2⟩

theorem blockWindow_disjoint_old (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Disjoint (blockWindow T d w i) (oldRegion L d w (blockOf L d i).1) := by
  refine disjoint_left.mpr fun x hx ho => ?_
  exact not_lt_of_ge (blockWindow_strip hd hN T w i x (mem_insert_of_mem hx)).1
    (mem_filter.mp ho).2

theorem blockWindow_congr (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {T T' : Finset (Site L)} {w : ℕ} {i : Site L}
    (h : ∀ x ∉ oldRegion L d w (blockOf L d i).1, x ∈ T ↔ x ∈ T') :
    blockWindow T d w i = blockWindow T' d w i := by
  ext x
  by_cases hx : x ∈ oldRegion L d w (blockOf L d i).1
  · have h1 := disjoint_right.mp (blockWindow_disjoint_old hd hN T w i) hx
    have h2 := disjoint_right.mp (blockWindow_disjoint_old hd hN T' w i) hx
    simp only [h1, h2]
  · simp only [blockWindow, fixedWindow, band, mem_union, mem_filter, mem_inter, h x hx]

theorem oldRegion_gap (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {w : ℕ} {i j : Site L} (hj : j ∈ oldRegion L d w (blockOf L d i).1) :
    w + 1 ≤ natDist i.1.val j.1.val := by
  have := (site_row_interval hd hN i).1
  have := (mem_filter.mp hj).2
  unfold natDist
  omega

theorem not_mem_oldRegion (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : i ∉ oldRegion L d w (blockOf L d i).1 :=
  fun hi => not_lt_of_ge ((Nat.sub_le _ _).trans (site_row_interval hd hN i).1)
    (mem_filter.mp hi).2

theorem not_mem_blockWindow (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) : i ∉ blockWindow T d w i := by
  intro h
  rcases mem_union.mp h with hf | hb
  · exact not_lt_of_ge (site_row_interval hd hN i).1 (mem_filter.mp hf).2.2
  · exact not_mem_blockPast d i (mem_inter.mp hb).2

/-- All possible block-comparison reveals are earlier in block order,
including sites lost by the actual mask. -/
theorem blockWindow_union_old_subset (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    blockWindow T d w i ∪ oldRegion L d w (blockOf L d i).1 ⊆ blockPast d i := by
  intro x hx
  rcases mem_union.mp hx with hb | ho
  · rcases mem_union.mp hb with hf | hc
    · exact mem_blockPast.mpr (Or.inl
        (mem_filter.mp (fixedWindow_subset_history hd hN T w _ hf)).2)
    · exact (mem_inter.mp hc).2
  · exact mem_blockPast.mpr (Or.inl ((row_lt_start_iff hd hN x _).mp
      ((mem_filter.mp ho).2.trans_le (Nat.sub_le _ _))))

theorem past_block_subset (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {w k j : ℕ} (hj : j ∈ pastRows L d w k) (c : ℕ) :
    blockSites L d (j,c) ⊆ oldRegion L d w k := by
  intro x hx
  have hi := (site_row_interval hd hN x).2
  have he : (blockOf L d x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
  rw [he] at hi
  exact mem_filter.mpr ⟨mem_univ _, hi.trans_le (mem_filter.mp hj).2⟩

/-- The area bound also holds for labels outside the grid, where the fiber is empty. -/
theorem blockSites_card_le (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (p : ℕ × ℕ) :
    (blockSites L d p).card ≤ (BandGeometry.side d)^2 := by
  by_cases hp : p ∈ grid (N_of_Ld L d)
  · exact (blockSites_card_bounds hd hN hp).2
  have he : blockSites L d p = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    exact hp ((mem_filter.mp hx).2 ▸ blockOf_in_grid hd hN x)
  rw [he, card_empty]
  exact Nat.zero_le _

/-- Future bands remain unread under every partial disclosure of the old region. -/
theorem future_disjoint (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L)
    {j : ℕ} (hj : (blockOf L d i).1 < j) (c : ℕ) :
    Disjoint (blockSites L d (j,c))
      (insert i (blockWindow T d w i ∪ oldRegion L d w (blockOf L d i).1)) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  have he : (blockOf L d x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
  rcases mem_insert.mp hs with rfl | hu
  · omega
  · rcases mem_blockPast.mp (blockWindow_union_old_subset hd hN T w i hu) with h | ⟨h, _⟩ <;>
      omega

/-- Every block strictly to the right in this band also remains unread. -/
theorem right_disjoint (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L)
    {c : ℕ} (hc : (blockOf L d i).2 < c) :
    Disjoint (blockSites L d ((blockOf L d i).1,c))
      (insert i (blockWindow T d w i ∪ oldRegion L d w (blockOf L d i).1)) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  have he : (blockOf L d x).1 = (blockOf L d i).1 := by
    rw [(mem_filter.mp hx).2]
  have he' : (blockOf L d x).2 = c := congrArg Prod.snd (mem_filter.mp hx).2
  rcases mem_insert.mp hs with rfl | hu
  · omega
  · rcases mem_blockPast.mp (blockWindow_union_old_subset hd hN T w i hu) with
      h | ⟨_, h | ⟨h, _⟩⟩ <;> omega

end
end Paper.BlockOrder
