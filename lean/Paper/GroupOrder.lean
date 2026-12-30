import Paper.GroupOrderGrid

/-!
# Both band histories on an arbitrary physical partition (SM S11)

The group-major enumeration is independent of the circuit and of all
losses. Only the proof uses it. The physical row-major sampler keeps its
original window, even for unequal group sizes and clipped boundary bands.
-/

set_option autoImplicit false
namespace Paper.GroupOrder
open Finset FinalLayer Paper.Circuit Paper.Sampler
open Paper.CoarseGrid (natDist)
noncomputable section
variable {L N D w k : ℕ} {P : Partition L N D}

/-- Complete past rows in Y, above the clipped window. -/
def pastRows (P : Partition L N D) (w k : ℕ) : Finset ℕ :=
  (range k).filter fun j => rowStart P (j + 1) ≤ rowStart P k - w

/-- All complete rows outside the current band and the preceding w physical rows. -/
def outsideRows (P : Partition L N D) (w k : ℕ) : Finset ℕ :=
  pastRows P w k ∪ Ico (k + 1) N

theorem outsideRows_card (P : Partition L N D) (w k : ℕ) :
    (outsideRows P w k).card = (pastRows P w k).card + (N - (k + 1)) := by
  have hdis : Disjoint (pastRows P w k) (Ico (k + 1) N) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    have := mem_range.mp (mem_filter.mp hj).1
    have := (mem_Ico.mp hj').1
    omega
  rw [outsideRows, card_union_of_disjoint hdis, Nat.card_Ico]

/-- Every counted row consists of whole blocks disjoint from any conditioning
set supported on the band and its preceding window. -/
theorem outsideRows_disjoint (P : Partition L N D)
    {S : Finset (Site L)} (hS : ∀ x ∈ S, rowStart P k - w ≤ x.1.val ∧
      x.1.val < rowStart P (k + 1))
    {j : ℕ} (hj : j ∈ outsideRows P w k) (c : ℕ) :
    Disjoint (blockSites P (j, c)) S := by
  refine disjoint_left.mpr fun x hx hxS => ?_
  have hi := site_row_interval P x
  have heq : (blockOf P x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
  rw [heq] at hi
  rcases mem_union.mp hj with hp | hf
  · exact not_le_of_gt (hi.2.trans_le (mem_filter.mp hp).2) (hS x hxS).1
  · exact not_le_of_gt (hS x hxS).2 ((rowStart_mono (mem_Ico.mp hf).1).trans hi.1)

/-- The clipped window can remove at most one partial past block row. -/
theorem past_cover (P : Partition L N D) (w k : ℕ) :
    rowStart P k ≤ D * (pastRows P w k).card + w + D := by
  let b := (pastRows P w k).card
  have hcut : rowStart P k - w ≤ rowStart P (b + 1) := by
    by_cases hb : k ≤ b + 1
    · exact (Nat.sub_le _ _).trans (rowStart_mono hb)
    by_contra! hlt
    have hsub : range (b + 1) ⊆ pastRows P w k := by
      intro j hj
      have h := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (rowStart_mono (show j + 1 ≤ b + 1 by omega)).trans hlt.le⟩
    have hcard : b + 1 ≤ b := by simpa only [card_range] using card_le_card hsub
    omega
  have hu := rowStart_le P (b + 1)
  rw [Nat.mul_add, Nat.mul_one] at hu
  change rowStart P k ≤ D * b + w + D
  omega

/-- With M = b + f one has L ≤ D M + w + 2D, including the top and bottom edges. -/
theorem complete_rows_cover (P : Partition L N D) (hk : k < N) (w : ℕ) :
    L ≤ D * (outsideRows P w k).card + w + 2 * D := by
  have hp := past_cover P w k
  have hc := rowStart_gap P (show k ≤ k + 1 by omega)
  rw [Nat.add_sub_cancel_left, Nat.mul_one] at hc
  have hf := rowStart_gap P (show k + 1 ≤ N from hk)
  rw [rowStart_end P] at hf
  rw [outsideRows_card, Nat.mul_add]
  omega

/-- Integer form of M ≥ L/(2D) for each admissible band. -/
theorem complete_rows_lower (P : Partition L N D) (hk : k < N)
    (hw : 4 * w ≤ L) (hbig : 12 * D ≤ L) :
    L ≤ 2 * D * (outsideRows P w k).card := by
  rw [Nat.mul_assoc]
  have := complete_rows_cover P hk w
  omega

/-- Reindex by the number f of future bands, as in the corner sum. -/
def pastCount (P : Partition L N D) (w f : ℕ) : ℕ :=
  (pastRows P w (N - (f + 1))).card

/-- Select the leftmost block of each exterior row. These give precisely
the three geometric inputs to the circuit two-point estimate. -/
theorem outside_witnesses (P : Partition L N D) (hk : k < N)
    {S : Finset (Site L)} (hS : ∀ x ∈ S, rowStart P k - w ≤ x.1.val ∧
      x.1.val < rowStart P (k + 1)) :
    ∃ A : Labels, A.card = (outsideRows P w k).card ∧ A ⊆ grid N ∧
      (∀ x : ↥S, blockOf P x.val ∉ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.1 ≠ b.1) := by
  have hN : 1 ≤ N := by omega
  refine ⟨(outsideRows P w k).image (fun j => (j, 0)),
    card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    refine grid_mem.mpr ⟨?_, hN⟩
    rcases mem_union.mp hj with hp | hf
    · exact (mem_range.mp (mem_filter.mp hp).1).trans hk
    · exact (mem_Ico.mp hf).2
  · intro x hx
    obtain ⟨j, hj, he⟩ := mem_image.mp hx
    exact disjoint_left.mp (outsideRows_disjoint P hS hj 0)
      (mem_filter.mpr ⟨mem_univ _, he.symm⟩) x.property
  · intro a ha b hb hab he
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j', _, rfl⟩ := mem_image.mp hb
    exact hab (Prod.ext he rfl)

/-- The fixed window before the band together with its retained row-major prefix,
written as the retained past clipped at the fixed window's upper boundary. -/
def extendedWindow (T : Finset (Site L)) (P : Partition L N D) (w : ℕ) (i : Site L) : Finset (Site L) :=
  (T ∩ Sampler.pastOf i).filter fun x => rowStart P (blockOf P i).1 - w ≤ x.1.val

theorem retainedWindow_subset (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Sampler.retainedWindow T w i ⊆ extendedWindow T P w i := by
  intro x hx
  obtain ⟨hxT, hxw⟩ := mem_inter.mp hx
  obtain ⟨hp, hw⟩ := mem_filter.mp hxw
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hxT, hp⟩, ?_⟩
  have := (site_row_interval P i).1
  omega

theorem extendedWindow_gap {T : Finset (Site L)} {i j : Site L}
    (hj : j ∈ extendedWindow T P w i \ Sampler.retainedWindow T w i) :
    w + 1 ≤ natDist i.1.val j.1.val := by
  obtain ⟨hjplus, hjwin⟩ := mem_sdiff.mp hj
  obtain ⟨hjT, hjpast⟩ := mem_inter.mp (mem_filter.mp hjplus).1
  have hjold : j ∈ Sampler.oldOf w i :=
    mem_sdiff.mpr ⟨hjpast, fun h => hjwin (mem_inter.mpr ⟨hjT, h⟩)⟩
  have := Sampler.oldOf_row_gap hjold
  unfold natDist
  omega

theorem extendedWindow_strip (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ x ∈ insert i (extendedWindow T P w i),
      rowStart P (blockOf P i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart P ((blockOf P i).1 + 1) := by
  intro x hx
  have hi := site_row_interval P i
  rcases mem_insert.mp hx with rfl | he
  · exact ⟨(Nat.sub_le _ _).trans hi.1, hi.2⟩
  obtain ⟨hp, hlow⟩ := mem_filter.mp he
  have hlt := (mem_filter.mp (mem_inter.mp hp).2).2
  have hle : (Sampler.rowMajor L ((Sampler.rowMajor L).symm x)).1.val ≤
      (Sampler.rowMajor L ((Sampler.rowMajor L).symm i)).1.val :=
    Nat.div_le_div_right (Nat.le_of_lt hlt)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  exact ⟨hlow, hle.trans_lt hi.2⟩

/-- Exact decomposition Bᵢ⁺ = Wₖ ∪ A_{<i}, including the truncated top window.
The second set is the physical-order prefix restricted to the same block row. -/
theorem extendedWindow_eq_union (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    extendedWindow T P w i =
      (T.filter fun x => rowStart P (blockOf P i).1 - w ≤ x.1.val ∧
        x.1.val < rowStart P (blockOf P i).1) ∪
      ((T ∩ Sampler.pastOf i).filter fun x => (blockOf P x).1 = (blockOf P i).1) := by
  ext x
  have hi := site_row_interval P i
  have hx := site_row_interval P x
  rw [mem_union]
  constructor
  · intro h
    have htop := (extendedWindow_strip P T w i x (mem_insert_of_mem h)).2
    obtain ⟨hp, hlow⟩ := mem_filter.mp h
    by_cases hbefore : x.1.val < rowStart P (blockOf P i).1
    · exact Or.inl (mem_filter.mpr ⟨(mem_inter.mp hp).1, hlow, hbefore⟩)
    right
    refine mem_filter.mpr ⟨hp, ?_⟩
    apply le_antisymm
    · by_contra! hlt
      exact not_le_of_gt htop ((rowStart_mono (Nat.succ_le_of_lt hlt)).trans hx.1)
    · by_contra! hlt
      exact hbefore (hx.2.trans_le (rowStart_mono (Nat.succ_le_of_lt hlt)))
  · rintro (h | h)
    · obtain ⟨hxT, hlow, hbefore⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨hxT, ?_⟩, hlow⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change x.1.val * L + x.2.val < i.1.val * L + i.2.val
      have hm := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (hbefore.trans_le hi.1))
      rw [Nat.succ_mul] at hm
      have := x.2.isLt
      omega
    · obtain ⟨hp, he⟩ := mem_filter.mp h
      rw [he] at hx
      exact mem_filter.mpr ⟨hp, (Nat.sub_le _ _).trans hx.1⟩

/-- Lexicographic priority of a site in the first chain rule of SM S2. -/
def blockKey (P : Partition L N D) (x : Site L) : ℕ ×ₗ ℕ ×ₗ Fin (L * L) :=
  toLex ((blockOf P x).1, toLex ((blockOf P x).2, (rowMajor L).symm x))

theorem blockKey_injective (P : Partition L N D) : Function.Injective (blockKey (L := L) P) := by
  intro x y he
  exact (rowMajor L).symm.injective
    (Prod.mk.inj (toLex.injective (Prod.mk.inj (toLex.injective he)).2)).2

/-- Dense zero-based index, even when successive blocks have unequal sizes. -/
def blockRank (P : Partition L N D) (i : Site L) : Fin (L * L) :=
  ⟨(univ.filter fun x => blockKey P x < blockKey P i).card, by
    have hi : i ∉ (univ.filter fun x => blockKey P x < blockKey P i) := by simp
    simpa only [Fintype.card_congr (rowMajor L).symm, Fintype.card_fin] using
      card_lt_univ_of_not_mem hi⟩

theorem blockRank_lt {x i : Site L} (hlt : blockKey P x < blockKey P i) :
    blockRank P x < blockRank P i := by
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  refine ssubset_def.mpr ⟨fun _ h => mem_filter.mpr
    ⟨mem_univ _, lt_trans (mem_filter.mp h).2 hlt⟩, ?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x, hlt⟩))).2

theorem blockRank_bijective (P : Partition L N D) : Function.Bijective (blockRank (L := L) P) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, Fintype.card_congr (rowMajor L).symm⟩
  intro x y h
  rcases lt_trichotomy (blockKey P x) (blockKey P y) with hlt | heq | hgt
  · exact ((blockRank_lt hlt).ne h).elim
  · exact blockKey_injective P heq
  · exact ((blockRank_lt hgt).ne h.symm).elim

/-- The global enumeration in block order. -/
def blockMajor (P : Partition L N D) : Fin (L * L) ≃ Site L :=
  (Equiv.ofBijective (blockRank P) (blockRank_bijective P)).symm

/-- All earlier sites in block order, prior to restricting to a mask. -/
def blockPast (P : Partition L N D) (i : Site L) : Finset (Site L) :=
  univ.filter fun x => (blockMajor P).symm x < (blockMajor P).symm i

theorem not_mem_blockPast (P : Partition L N D) (i : Site L) : i ∉ blockPast P i := by simp [blockPast]

/-- The rank comparison reads off whole earlier bands, then whole blocks to
the left, then only the row-major prefix inside the target block. -/
theorem mem_blockPast {x i : Site L} :
    x ∈ blockPast P i ↔
      (blockOf P x).1 < (blockOf P i).1 ∨
      (blockOf P x).1 = (blockOf P i).1 ∧
        ((blockOf P x).2 < (blockOf P i).2 ∨
        (blockOf P x).2 = (blockOf P i).2 ∧ x ∈ pastOf i) := by
  have hlt : blockRank P x < blockRank P i ↔ blockKey P x < blockKey P i := by
    refine ⟨fun h => ?_, blockRank_lt⟩
    rcases lt_trichotomy (blockKey P x) (blockKey P i) with hl | he | hg
    · exact hl
    · exact (h.ne (congrArg (blockRank P) (blockKey_injective P he))).elim
    · exact (not_lt_of_ge (blockRank_lt hg).le h).elim
  simp only [blockPast, mem_filter, mem_univ, true_and]
  change blockRank P x < blockRank P i ↔ _
  simp only [hlt, blockKey, Prod.Lex.toLex_lt_toLex, pastOf, mem_filter, mem_univ, true_and]

/-- Retained sites of the target block row. -/
def band (T : Finset (Site L)) (P : Partition L N D) (k : ℕ) : Finset (Site L) :=
  T.filter fun x => (blockOf P x).1 = k

/-- Retained sites of all preceding block rows. -/
def history (T : Finset (Site L)) (P : Partition L N D) (k : ℕ) : Finset (Site L) :=
  T.filter fun x => (blockOf P x).1 < k

/-- Fixed last `w` physical rows before the band, truncated at the top. -/
def fixedWindow (T : Finset (Site L)) (P : Partition L N D) (w k : ℕ) : Finset (Site L) :=
  T.filter fun x => rowStart P k - w ≤ x.1.val ∧ x.1.val < rowStart P k

/-- All sites above the clipped window, including eventual losses. -/
def oldRegion (P : Partition L N D) (w k : ℕ) : Finset (Site L) :=
  univ.filter fun x => x.1.val < rowStart P k - w

/-- The common conditioning sites for the block comparison at `i`. -/
def blockWindow (T : Finset (Site L)) (P : Partition L N D) (w : ℕ) (i : Site L) : Finset (Site L) :=
  fixedWindow T P w (blockOf P i).1 ∪
    (band T P (blockOf P i).1 ∩ blockPast P i)

theorem history_succ (T : Finset (Site L)) (P : Partition L N D) (k : ℕ) :
    history T P (k + 1) = history T P k ∪ band T P k := by
  ext x
  simp only [history, band, mem_filter, mem_union, ← and_or_left]
  exact and_congr_right fun _ => by omega

theorem row_lt_start_iff (P : Partition L N D) (x : Site L) (k : ℕ) :
    x.1.val < rowStart P k ↔ (blockOf P x).1 < k := by
  have hx := site_row_interval P x
  constructor
  · intro h
    by_contra! hge
    exact not_le_of_gt h ((rowStart_mono hge).trans hx.1)
  · exact fun h => hx.2.trans_le (rowStart_mono (Nat.succ_le_of_lt h))

theorem history_split (P : Partition L N D)
    (T : Finset (Site L)) (w k : ℕ) :
    history T P k = fixedWindow T P w k ∪ (T ∩ oldRegion P w k) := by
  ext x
  simp only [history, fixedWindow, oldRegion, mem_filter, mem_union, mem_inter,
    mem_univ, true_and, ← row_lt_start_iff P, ← and_or_left]
  exact and_congr_right fun _ => by omega

theorem fixedWindow_subset_history (P : Partition L N D)
    (T : Finset (Site L)) (w k : ℕ) :
    fixedWindow T P w k ⊆ history T P k := by
  rw [history_split P T w k]
  exact subset_union_left

theorem extendedWindow_split (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    extendedWindow T P w i = fixedWindow T P w (blockOf P i).1 ∪
      (band T P (blockOf P i).1 ∩ pastOf i) := by
  rw [extendedWindow_eq_union P T w i]
  ext x
  simp only [band, fixedWindow, mem_filter, mem_inter, mem_union]
  tauto

theorem blockWindow_strip (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ x ∈ insert i (blockWindow T P w i),
      rowStart P (blockOf P i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart P ((blockOf P i).1 + 1) := by
  intro x hx
  have hi := site_row_interval P i
  rcases mem_insert.mp hx with rfl | h
  · exact ⟨(Nat.sub_le _ _).trans hi.1, hi.2⟩
  rcases mem_union.mp h with hf | hb
  · have hr := (mem_filter.mp hf).2
    exact ⟨hr.1, hr.2.trans (hi.1.trans_lt hi.2)⟩
  · have hr := site_row_interval P x
    rw [(mem_filter.mp (mem_inter.mp hb).1).2] at hr
    exact ⟨(Nat.sub_le _ _).trans hr.1, hr.2⟩

theorem blockWindow_disjoint_old (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Disjoint (blockWindow T P w i) (oldRegion P w (blockOf P i).1) := by
  refine disjoint_left.mpr fun x hx ho => ?_
  exact not_lt_of_ge (blockWindow_strip P T w i x (mem_insert_of_mem hx)).1
    (mem_filter.mp ho).2

theorem blockWindow_congr (P : Partition L N D)
    {T T' : Finset (Site L)} {w : ℕ} {i : Site L}
    (h : ∀ x ∉ oldRegion P w (blockOf P i).1, x ∈ T ↔ x ∈ T') :
    blockWindow T P w i = blockWindow T' P w i := by
  ext x
  by_cases hx : x ∈ oldRegion P w (blockOf P i).1
  · have h1 := disjoint_right.mp (blockWindow_disjoint_old P T w i) hx
    have h2 := disjoint_right.mp (blockWindow_disjoint_old P T' w i) hx
    simp only [h1, h2]
  · simp only [blockWindow, fixedWindow, band, mem_union, mem_filter, mem_inter, h x hx]

theorem oldRegion_gap (P : Partition L N D)
    {w : ℕ} {i j : Site L} (hj : j ∈ oldRegion P w (blockOf P i).1) :
    w + 1 ≤ natDist i.1.val j.1.val := by
  have := (site_row_interval P i).1
  have := (mem_filter.mp hj).2
  unfold natDist
  omega

theorem not_mem_oldRegion (P : Partition L N D)
    (w : ℕ) (i : Site L) : i ∉ oldRegion P w (blockOf P i).1 :=
  fun hi => not_lt_of_ge ((Nat.sub_le _ _).trans (site_row_interval P i).1)
    (mem_filter.mp hi).2

theorem not_mem_blockWindow (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) : i ∉ blockWindow T P w i := by
  intro h
  rcases mem_union.mp h with hf | hb
  · exact not_lt_of_ge (site_row_interval P i).1 (mem_filter.mp hf).2.2
  · exact not_mem_blockPast P i (mem_inter.mp hb).2

/-- All possible block-comparison reveals are earlier in block order,
including sites lost by the actual mask. -/
theorem blockWindow_union_old_subset (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    blockWindow T P w i ∪ oldRegion P w (blockOf P i).1 ⊆ blockPast P i := by
  intro x hx
  rcases mem_union.mp hx with hb | ho
  · rcases mem_union.mp hb with hf | hc
    · exact mem_blockPast.mpr (Or.inl
        (mem_filter.mp (fixedWindow_subset_history P T w _ hf)).2)
    · exact (mem_inter.mp hc).2
  · exact mem_blockPast.mpr (Or.inl ((row_lt_start_iff P x _).mp
      ((mem_filter.mp ho).2.trans_le (Nat.sub_le _ _))))

theorem past_block_subset (P : Partition L N D)
    {w k j : ℕ} (hj : j ∈ pastRows P w k) (c : ℕ) :
    blockSites P (j,c) ⊆ oldRegion P w k := by
  intro x hx
  have hi := (site_row_interval P x).2
  have he : (blockOf P x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
  rw [he] at hi
  exact mem_filter.mpr ⟨mem_univ _, hi.trans_le (mem_filter.mp hj).2⟩

/-- Future bands remain unread under every partial disclosure of the old region. -/
theorem future_disjoint (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L)
    {j : ℕ} (hj : (blockOf P i).1 < j) (c : ℕ) :
    Disjoint (blockSites P (j,c))
      (insert i (blockWindow T P w i ∪ oldRegion P w (blockOf P i).1)) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  have he : (blockOf P x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
  rcases mem_insert.mp hs with rfl | hu
  · omega
  · rcases mem_blockPast.mp (blockWindow_union_old_subset P T w i hu) with h | ⟨h, _⟩ <;>
      omega

/-- Every block strictly to the right in this band also remains unread. -/
theorem right_disjoint (P : Partition L N D)
    (T : Finset (Site L)) (w : ℕ) (i : Site L)
    {c : ℕ} (hc : (blockOf P i).2 < c) :
    Disjoint (blockSites P ((blockOf P i).1,c))
      (insert i (blockWindow T P w i ∪ oldRegion P w (blockOf P i).1)) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  have he : (blockOf P x).1 = (blockOf P i).1 := by
    rw [(mem_filter.mp hx).2]
  have he' : (blockOf P x).2 = c := congrArg Prod.snd (mem_filter.mp hx).2
  rcases mem_insert.mp hs with rfl | hu
  · omega
  · rcases mem_blockPast.mp (blockWindow_union_old_subset P T w i hu) with
      h | ⟨_, h | ⟨h, _⟩⟩ <;> omega

end
end Paper.GroupOrder
