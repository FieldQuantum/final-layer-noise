import Paper.Seeded.CoarseGrid
import Paper.Seeded.Sampler

/-!
# Band geometry for the refined window estimate

The arXiv supplement, §S4D (§sm:bands), uses two orders on the *same*
circuit and fixed mask. All coordinates in this file are zero-based. A
physical band means an entire row of balanced blocks. The strip above a
band is measured in physical rows, not in blocks.

All prefixes are defined before intersecting with the retained set. This
keeps the discarded past independent of the mask on that past. An unread
block must avoid the conditioning record **and both endpoints**.
-/

set_option autoImplicit false

namespace Paper.Seeded.BandGeometry

open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.Sampler

noncomputable section

variable {L d w k : ℕ}

/-- Maximum side of a block in the concrete balanced grid. -/
def D (d : ℕ) := 40 * d * K_of_d d

/-- Physical coordinate of the first site in coarse interval k. -/
def start (L d k : ℕ) :=
  axisStart L (N_of_Ld L d * K_of_d d) (k * K_of_d d)

/-- Coarse interval containing a valid physical coordinate. -/
def whichBlock (L d x : ℕ) :=
  axisIndex L (N_of_Ld L d * K_of_d d) x / K_of_d d

def bandRow (d : ℕ) (i : Site L) := (blockOf L d i).1
def bandCol (d : ℕ) (i : Site L) := (blockOf L d i).2

/-- Physical sites of one block row. -/
def band (d k : ℕ) : Finset (Site L) :=
  univ.filter fun j => bandRow d j = k

/-- The w physical rows immediately preceding band k, clipped at the top. -/
def above (d w k : ℕ) : Finset (Site L) :=
  univ.filter fun j => j.1.1 < start L d k ∧ start L d k ≤ j.1.1 + w

/-- All sites in the past before the strip. This is Y, including lost sites. -/
def earlier (d w k : ℕ) : Finset (Site L) :=
  univ.filter fun j => j.1.1 + w < start L d k

/-- Bᵇˡᵏ before intersecting with the retained set. -/
def blockPrefix (d w : ℕ) (i : Site L) : Finset (Site L) :=
  above d w (bandRow d i) ∪
    (band d (bandRow d i)).filter fun j =>
      bandCol d j < bandCol d i ∨ bandCol d j = bandCol d i ∧ j ∈ pastOf i

/-- B⁺ before intersecting with the retained set. -/
def rowPrefix (d w : ℕ) (i : Site L) : Finset (Site L) :=
  above d w (bandRow d i) ∪ (band d (bandRow d i)).filter fun j => j ∈ pastOf i

/-- b counts the complete block rows strictly before the first strip site.
At w = 0, the boundary site lies in the target's own band. -/
def pastCount (d w : ℕ) (i : Site L) :=
  whichBlock L d (start L d (bandRow d i) - w)

/-- f counts all rows below the target band. -/
def futureCount (d : ℕ) (i : Site L) := N_of_Ld L d - (bandRow d i + 1)

/-- t counts all columns strictly to the target's right. -/
def rightCount (d : ℕ) (i : Site L) := N_of_Ld L d - (bandCol d i + 1)

/-- All blocks avoiding an arbitrary set of exposed sites, including endpoints. -/
def unread (d : ℕ) (F : Finset (Site L)) : Labels :=
  grid (N_of_Ld L d) \ F.image (blockOf L d)

/-! ## Physical endpoints of the balanced intervals -/

theorem D_pos (hd : 1 ≤ d) : 0 < D d :=
  Nat.mul_pos (Nat.mul_pos (by decide) hd) (K_of_d_pos hd)

theorem blocks_pos (hd : 1 ≤ d) (hL : 12 * D d ≤ L) : 1 ≤ N_of_Ld L d := by
  have hp : 0 < 20 * d * K_of_d d := Nat.mul_pos (Nat.mul_pos (by decide) hd) (K_of_d_pos hd)
  rw [N_of_Ld, Nat.le_div_iff_mul_le hp]
  unfold D at hL
  nlinarith

theorem start_zero (L d : ℕ) : start L d 0 = 0 := by
  simp [start, axisStart_zero]

theorem start_end (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    start L d (N_of_Ld L d) = L :=
  axisStart_end (Nat.mul_pos hN (K_of_d_pos hd))

theorem start_mono {a b : ℕ} (hab : a ≤ b) : start L d a ≤ start L d b :=
  axisStart_mono (Nat.mul_le_mul_right _ hab)

theorem start_gap (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {a b : ℕ} (hab : a ≤ b) :
    start L d b - start L d a ≤ (b - a) * D d := by
  have h := axisStart_gap_le (L := L) (M := N_of_Ld L d * K_of_d d)
    (Nat.mul_le_mul_right (K_of_d d) hab)
  refine h.trans ?_
  rw [← Nat.sub_mul]
  refine (Nat.mul_le_mul_left _ (cell_width_bounds hd hN).2).trans ?_
  unfold D
  exact le_of_eq (by ring)

theorem start_next (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (a : ℕ) :
    start L d (a+1) ≤ start L d a + D d := by
  have h := start_gap hd hN (show a ≤ a + 1 by omega)
  rw [Nat.add_sub_cancel_left, one_mul] at h
  omega

theorem start_le (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (a : ℕ) :
    start L d a ≤ a * D d := by
  simpa only [start_zero, Nat.sub_zero] using start_gap hd hN (Nat.zero_le a)

theorem blocks_cover (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    L ≤ N_of_Ld L d * D d :=
  (start_end hd hN).symm.le.trans (start_le hd hN _)

theorem whichBlock_spec (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {x : ℕ} (hx : x < L) :
    start L d (whichBlock L d x) ≤ x ∧ x < start L d (whichBlock L d x + 1) := by
  have hK := K_of_d_pos hd
  have hm := Nat.mul_pos hN hK
  have hq : 0 < L / (N_of_Ld L d * K_of_d d) := by
    have := (cell_width_bounds hd hN).1
    omega
  obtain ⟨hlo, hhi⟩ := axisIndex_spec hm hq hx
  let j := axisIndex L (N_of_Ld L d * K_of_d d) x
  have hleft : whichBlock L d x * K_of_d d ≤ j := Nat.div_mul_le_self _ _
  have hright : j+1 ≤ (whichBlock L d x + 1) * K_of_d d :=
    (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
  exact ⟨(axisStart_mono hleft).trans hlo, hhi.trans_le (axisStart_mono hright)⟩

theorem row_spec (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (i : Site L) :
    start L d (bandRow d i) ≤ i.1.1 ∧ i.1.1 < start L d (bandRow d i + 1) :=
  whichBlock_spec hd hN i.1.2

theorem bandRow_lt (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (i : Site L) :
    bandRow d i < N_of_Ld L d :=
  (grid_mem.mp (blockOf_in_grid hd hN i)).1

theorem bandCol_lt (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (i : Site L) :
    bandCol d i < N_of_Ld L d :=
  (grid_mem.mp (blockOf_in_grid hd hN i)).2

theorem row_lt_start (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (j : Site L) (k : ℕ) :
    j.1.1 < start L d k ↔ bandRow d j < k := by
  obtain ⟨h1,h2⟩ := row_spec hd hN j
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge ((start_mono hn).trans h1)) h
  · exact fun h => h2.trans_le (start_mono h)

theorem bandRow_mono (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {j i : Site L} (hji : j.1.1 ≤ i.1.1) : bandRow d j ≤ bandRow d i := by
  exact Nat.le_of_lt_succ ((row_lt_start hd hN j _).mp (hji.trans_lt (row_spec hd hN i).2))


/-! ## The two prefixes and their relation to the physical row sampler -/

theorem above_before (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {j : Site L} (hj : j ∈ above d w k) : bandRow d j < k :=
  (row_lt_start hd hN j k).mp (mem_filter.mp hj).2.1

theorem earlier_before (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {j : Site L} (hj : j ∈ earlier d w k) : bandRow d j < k :=
  (row_lt_start hd hN j k).mp ((Nat.le_add_right _ _).trans_lt (mem_filter.mp hj).2)

theorem earlier_inter (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w k : ℕ) :
    T ∩ earlier d w k = (T.filter fun j => bandRow d j < k) \ above d w k := by
  ext j
  simp only [mem_inter, earlier, mem_filter, mem_univ, true_and, mem_sdiff, above,
    ← row_lt_start hd hN]
  constructor
  · rintro ⟨hj,hgap⟩
    exact ⟨⟨hj, by omega⟩, fun h => (not_le.mpr hgap) h.2⟩
  · rintro ⟨⟨hj,hb⟩,hn⟩
    exact ⟨hj, lt_of_not_ge fun h => hn ⟨hb,h⟩⟩

theorem earlier_inter_compl (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (S : Finset (Site L)) (w k : ℕ) :
    earlier d w k \ S =
      ((univ \ S).filter fun j => bandRow d j < k) \ above d w k := by
  rw [← earlier_inter hd hN]
  ext j
  simp [and_comm]

theorem blockPrefix_inter (T : Finset (Site L)) (d w : ℕ) (i : Site L) :
    T ∩ blockPrefix d w i = (T ∩ above d w (bandRow d i)) ∪
      ((T.filter fun j => bandRow d j = bandRow d i).filter fun j =>
        bandCol d j < bandCol d i ∨ bandCol d j = bandCol d i ∧ j ∈ pastOf i) := by
  ext j
  simp only [blockPrefix, band, mem_inter, mem_union, mem_filter, mem_univ, true_and,
    and_or_left, and_assoc]

theorem rowPrefix_inter (T : Finset (Site L)) (d w : ℕ) (i : Site L) :
    T ∩ rowPrefix d w i = (T ∩ above d w (bandRow d i)) ∪
      ((T.filter fun j => bandRow d j = bandRow d i).filter fun j => j ∈ pastOf i) := by
  ext j
  simp only [rowPrefix, band, mem_inter, mem_union, mem_filter, mem_univ, true_and,
    and_or_left, and_assoc]

theorem past_row_le {i j : Site L} (hj : j ∈ pastOf i) : j.1.1 ≤ i.1.1 := by
  simp only [pastOf, mem_filter, mem_univ, true_and, rowMajor, Equiv.coe_fn_symm_mk,
    Fin.lt_def] at hj
  by_contra! h
  have h1 := Nat.mul_le_mul_right L (show i.1.1 + 1 ≤ j.1.1 from h)
  rw [Nat.add_mul, one_mul] at h1
  have := i.2.2
  omega

theorem earlier_mem_past {i j : Site L} (hj : j.1.1 < i.1.1) : j ∈ pastOf i := by
  simp only [pastOf, mem_filter, mem_univ, true_and, rowMajor, Equiv.coe_fn_symm_mk,
    Fin.lt_def]
  have h1 := Nat.mul_le_mul_right L (show j.1.1 + 1 ≤ i.1.1 from hj)
  rw [Nat.add_mul, one_mul] at h1
  have := j.2.2
  omega

theorem rowPrefix_subset_pastOf (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : rowPrefix d w i ⊆ pastOf i := by
  intro j hj
  rcases mem_union.mp hj with ha | hb
  · exact earlier_mem_past ((mem_filter.mp ha).2.1.trans_le (row_spec hd hN i).1)
  · exact (mem_filter.mp hb).2

theorem windowOf_subset_rowPrefix (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : windowOf w i ⊆ rowPrefix d w i := by
  intro j hj
  obtain ⟨hp,hgap⟩ := mem_filter.mp hj
  rcases (bandRow_mono hd hN (past_row_le hp)).lt_or_eq with h | h
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,
      (row_lt_start hd hN j _).mpr h, (row_spec hd hN i).1.trans hgap⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hp⟩))

theorem retainedWindow_subset_rowPrefix (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    retainedWindow T w i ⊆ T ∩ rowPrefix d w i :=
  inter_subset_inter (Subset.refl _) (windowOf_subset_rowPrefix hd hN w i)

theorem self_notMem_blockPrefix (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : i ∉ blockPrefix d w i := by
  intro h
  rcases mem_union.mp h with h | h
  · exact (lt_irrefl _) (above_before hd hN h)
  · exact (mem_filter.mp h).2.elim (lt_irrefl _) (fun a => not_mem_pastOf i a.2)

theorem self_notMem_earlier (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : i ∉ earlier d w (bandRow d i) :=
  fun h => (lt_irrefl _) (earlier_before hd hN h)

theorem disjoint_earlier_blockPrefix (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : Disjoint (earlier d w (bandRow d i)) (blockPrefix d w i) := by
  apply disjoint_left.mpr
  intro j hy hb
  rcases mem_union.mp hb with ha | ha
  · exact (not_le.mpr (mem_filter.mp hy).2) (mem_filter.mp ha).2.2
  · exact (earlier_before hd hN hy).ne (mem_filter.mp (mem_filter.mp ha).1).2

theorem earlier_gap (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {i j : Site L}
    (hj : j ∈ earlier d w (bandRow d i)) : j.1.1 + w < i.1.1 :=
  (mem_filter.mp hj).2.trans_le (row_spec hd hN i).1

theorem row_reveal_gap (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {T : Finset (Site L)} {i j : Site L}
    (hj : j ∈ (T ∩ rowPrefix d w i) \ retainedWindow T w i) :
    j.1.1 + w < i.1.1 := by
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨ht,hp⟩ := mem_inter.mp hj
  exact oldOf_row_gap (mem_sdiff.mpr ⟨rowPrefix_subset_pastOf hd hN w i hp,
    fun h => hj' (mem_inter.mpr ⟨ht,h⟩)⟩)


/-! ## The counts b, f, t and the lower bound on M = b + f -/

theorem pastCount_spec (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ) (i : Site L) :
    start L d (pastCount d w i) ≤ start L d (bandRow d i) - w ∧
      start L d (bandRow d i) - w < start L d (pastCount d w i + 1) :=
  whichBlock_spec hd hN ((Nat.sub_le _ _).trans_lt ((row_spec hd hN i).1.trans_lt i.1.2))

theorem pastCount_le (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ) (i : Site L) :
    pastCount d w i ≤ bandRow d i := by
  by_contra! h
  have h1 := (row_spec hd hN i).2.trans_le (start_mono h)
  have h2 := (pastCount_spec hd hN w i).1
  have h3 := (row_spec hd hN i).1
  omega

/-- Exact coarse row characterization, including a possible partially read band. -/
theorem pastCount_iff (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ) (i : Site L) (r : ℕ) :
    r < pastCount d w i ↔ start L d (r + 1) ≤ start L d (bandRow d i) - w := by
  obtain ⟨hlo,hhi⟩ := pastCount_spec hd hN w i
  constructor
  · exact fun h => (start_mono h).trans hlo
  · intro h
    by_contra! hn
    exact (not_lt_of_ge ((start_mono (Nat.succ_le_succ hn)).trans h)) hhi

theorem past_row_mem_earlier (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i j : Site L} (hj : bandRow d j < pastCount d w i) : j ∈ earlier d w (bandRow d i) := by
  have h := (row_spec hd hN j).2.trans_le ((pastCount_iff hd hN w i _).mp hj)
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem past_block_subset (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i : Site L} {r : ℕ} (hr : r < pastCount d w i) (c : ℕ) :
    blockSites L d (r,c) ⊆ earlier d w (bandRow d i) := by
  intro j hj
  have hrow : bandRow d j = r := congrArg Prod.fst (mem_filter.mp hj).2
  exact past_row_mem_earlier hd hN (hrow.trans_lt hr)

/-- At most w physical rows in the preceding strip, plus the target band
and at most one partially touched band. The 2 here improves the slack 3
in the manuscript. -/
theorem cover_physical_rows (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ) (i : Site L) :
    L ≤ w + (pastCount d w i + futureCount d i + 2) * D d := by
  have hp := (pastCount_spec hd hN w i).2
  have hb := start_next hd hN (pastCount d w i)
  have hs := start_le hd hN (pastCount d w i)
  have ht := start_next hd hN (bandRow d i)
  have hf : L - start L d (bandRow d i + 1) ≤ futureCount d i * D d := by
    have hg := start_gap hd hN (show bandRow d i + 1 ≤ N_of_Ld L d from bandRow_lt hd hN i)
    rw [start_end hd hN] at hg
    exact hg
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem complete_rows_cover (hd : 1 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (i : Site L) :
    L ≤ 2 * D d * (pastCount d w i + futureCount d i) := by
  have h := cover_physical_rows hd (blocks_pos hd hL) w i
  rw [Nat.add_mul] at h
  rw [Nat.mul_assoc, Nat.mul_comm (D d)]
  omega

/-- Both size hypotheses used in the binomial gain calculation,
with real division rather than floor division. -/
theorem complete_rows_real (hd : 1 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (i : Site L) :
    (L : ℝ) / D d ≤ N_of_Ld L d ∧
    (L : ℝ) / (2 * (D d : ℝ)) ≤ (pastCount d w i : ℝ) + futureCount d i := by
  have hp : (0 : ℝ) < D d := by exact_mod_cast D_pos hd
  constructor
  · apply (div_le_iff₀ hp).mpr
    exact_mod_cast blocks_cover hd (blocks_pos hd hL)
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D d : ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast complete_rows_cover hd hL hw i

theorem futureCount_lt (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (i : Site L) :
    futureCount d i < N_of_Ld L d := by
  have := bandRow_lt hd hN i
  unfold futureCount
  omega

theorem rightCount_lt (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (i : Site L) :
    rightCount d i < N_of_Ld L d := by
  have := bandCol_lt hd hN i
  unfold rightCount
  omega

/-- Corner multiplicity for the final geometric series. A fixed pair of
distances determines at most one block. -/
theorem count_fiber_bound (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (f t : ℕ) :
    (univ.filter (fun i : Site L => futureCount d i = f ∧ rightCount d i = t)).card ≤
      blockCap d := by
  let v : Point := (N_of_Ld L d - (f+1), N_of_Ld L d - (t+1))
  have hv : v ∈ grid (N_of_Ld L d) := by
    apply grid_mem.mpr
    dsimp only [v]
    omega
  refine (card_le_card ?_).trans (blockSites_card_bounds hd hN hv).2
  intro i hi
  obtain ⟨hf,ht⟩ := (mem_filter.mp hi).2
  have hrow := bandRow_lt hd hN i
  have hcol := bandCol_lt hd hN i
  unfold futureCount at hf
  unfold rightCount at ht
  refine mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ ?_⟩
  · change bandRow d i = N_of_Ld L d - (f+1)
    omega
  · change bandCol d i = N_of_Ld L d - (t+1)
    omega


/-! ## Which rows and columns are still unread? -/

theorem unread_subset (d : ℕ) (F : Finset (Site L)) :
    unread d F ⊆ grid (N_of_Ld L d) := sdiff_subset

theorem exposed_not_unread (d : ℕ) {F : Finset (Site L)} {j : Site L} (hj : j ∈ F) :
    blockOf L d j ∉ unread d F :=
  fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ hj)

theorem unread_of_disjoint {F : Finset (Site L)} {v : Point} (hv : v ∈ grid (N_of_Ld L d))
    (hdj : Disjoint (blockSites L d v) F) : v ∈ unread d F := by
  refine mem_sdiff.mpr ⟨hv, ?_⟩
  intro he
  obtain ⟨j,hj,hv'⟩ := mem_image.mp he
  exact disjoint_left.mp hdj (mem_filter.mpr ⟨mem_univ _,hv'⟩) hj

theorem unread_of_missing {F : Finset (Site L)} {v : Point} (hv : v ∈ grid (N_of_Ld L d))
    (hmiss : ∀ j ∈ F, blockOf L d j ≠ v) : v ∈ unread d F := by
  refine mem_sdiff.mpr ⟨hv, ?_⟩
  intro h
  obtain ⟨j,hj,hv'⟩ := mem_image.mp h
  exact hmiss j hj hv'

/-- Monotonicity is used when inserting another revealed site. -/
theorem unread_anti (d : ℕ) {F G : Finset (Site L)} (h : F ⊆ G) :
    unread d G ⊆ unread d F := by
  intro v hv
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun ha =>
    (mem_sdiff.mp hv).2 (image_subset_image h ha)⟩

theorem block_exposed (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {i j : Site L}
    (hj : j ∈ insert i (blockPrefix d w i ∪ earlier d w (bandRow d i))) :
    bandRow d j ≤ bandRow d i ∧
      (bandRow d j = bandRow d i → bandCol d j ≤ bandCol d i) := by
  rcases mem_insert.mp hj with rfl | hj
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  rcases mem_union.mp hj with hp | hy
  · rcases mem_union.mp hp with ha | hb
    · have ht := above_before hd hN ha
      exact ⟨ht.le, fun he => False.elim (ht.ne he)⟩
    · obtain ⟨hj,hord⟩ := mem_filter.mp hb
      exact ⟨(mem_filter.mp hj).2.le, fun _ => hord.elim le_of_lt (fun h => h.1.le)⟩
  · have ht := earlier_before hd hN hy
    exact ⟨ht.le, fun he => False.elim (ht.ne he)⟩

theorem row_exposed (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {i j : Site L}
    (hj : j ∈ insert i (rowPrefix d w i)) :
    pastCount d w i ≤ bandRow d j ∧ bandRow d j ≤ bandRow d i := by
  rcases mem_insert.mp hj with rfl | hj
  · exact ⟨pastCount_le hd hN _ _, le_rfl⟩
  rcases mem_union.mp hj with ha | hb
  · refine ⟨?_,(above_before hd hN ha).le⟩
    by_contra! h
    exact (not_le.mpr (mem_filter.mp (past_row_mem_earlier hd hN h)).2) (mem_filter.mp ha).2.2
  · rw [(mem_filter.mp (mem_filter.mp hb).1).2]
    exact ⟨pastCount_le hd hN _ _,le_rfl⟩

/-- A family of past row witnesses can be combined with *all* future
rows. No condition is needed on the columns of the witnesses. -/
theorem past_future_unread (hN : 1 ≤ N_of_Ld L d)
    {i : Site L} {F : Finset (Site L)} (hF : ∀ x ∈ F, bandRow d x ≤ bandRow d i)
    (s : Finset ℕ) (hs : s ⊆ range (bandRow d i))
    (hu : ∀ r ∈ s, ∃ c < N_of_Ld L d, (r,c) ∈ unread d F) :
    s.card + futureCount d i ≤ ((unread d F).image Prod.fst).card := by
  let u := Ico (bandRow d i + 1) (N_of_Ld L d)
  have hdj : Disjoint s u := by
    apply disjoint_left.mpr
    intro r hr hr'
    exact (not_le.mpr (mem_range.mp (hs hr))) (Nat.le_of_succ_le (mem_Ico.mp hr').1)
  have hsub : s ∪ u ⊆ (unread d F).image Prod.fst := by
    intro r hr
    rcases mem_union.mp hr with hrs | hru
    · obtain ⟨c,_,hc⟩ := hu r hrs
      exact mem_image.mpr ⟨(r,c),hc,rfl⟩
    · obtain ⟨hlo,hhi⟩ := mem_Ico.mp hru
      refine mem_image.mpr ⟨(r,0),unread_of_missing (grid_mem.mpr ⟨hhi,hN⟩) ?_,rfl⟩
      intro x hx he
      have hrx : bandRow d x = r := congrArg Prod.fst he
      exact (not_lt_of_ge (hF x hx)) (show bandRow d i < bandRow d x by omega)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdj, show u = Ico (bandRow d i + 1) (N_of_Ld L d) from rfl,
    Nat.card_Ico] at hc
  exact hc

theorem block_rows_unread (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i : Site L} {F : Finset (Site L)}
    (hF : F ⊆ insert i (blockPrefix d w i ∪ earlier d w (bandRow d i)))
    (s : Finset ℕ) (hs : s ⊆ range (pastCount d w i))
    (hu : ∀ r ∈ s, ∃ c < N_of_Ld L d, (r,c) ∈ unread d F) :
    s.card + futureCount d i ≤ ((unread d F).image Prod.fst).card :=
  past_future_unread hN (fun _ hx => (block_exposed hd hN (hF hx)).1) s
    (hs.trans (range_mono (pastCount_le hd hN w i))) hu

theorem future_unread (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i : Site L} {F : Finset (Site L)}
    (hF : F ⊆ insert i (blockPrefix d w i ∪ earlier d w (bandRow d i))) :
    futureCount d i ≤ ((unread d F).image Prod.fst).card := by
  simpa using block_rows_unread hd hN hF ∅ (empty_subset _) (by simp)

theorem right_unread (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i : Site L} {F : Finset (Site L)}
    (hF : F ⊆ insert i (blockPrefix d w i ∪ earlier d w (bandRow d i))) :
    rightCount d i ≤ ((unread d F).image Prod.snd).card := by
  have hs : Ico (bandCol d i + 1) (N_of_Ld L d) ⊆ (unread d F).image Prod.snd := by
    intro c hc
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hc
    refine mem_image.mpr ⟨(bandRow d i,c),
      unread_of_missing (grid_mem.mpr ⟨bandRow_lt hd hN i,hhi⟩) ?_,rfl⟩
    intro j hj he
    have hr := congrArg Prod.fst he
    change bandRow d j = bandRow d i at hr
    have hc' : bandCol d j = c := congrArg Prod.snd he
    have := (block_exposed hd hN (hF hj)).2 hr
    omega
  simpa only [Nat.card_Ico, rightCount] using card_le_card hs

/-- During the physical-row comparison all M = b+f rows remain unread,
even when i and the current reveal are added to the record F. -/
theorem row_rows_unread (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i : Site L} {F : Finset (Site L)} (hF : F ⊆ insert i (rowPrefix d w i)) :
    pastCount d w i + futureCount d i ≤ ((unread d F).image Prod.fst).card := by
  have hbi := pastCount_le hd hN w i
  suffices h : (range (pastCount d w i)).card + futureCount d i ≤
      ((unread d F).image Prod.fst).card by simpa only [card_range] using h
  apply past_future_unread hN (fun _ hx => (row_exposed hd hN (hF hx)).2) _ (range_mono hbi)
  intro r hr
  have hr' := mem_range.mp hr
  have hrN := hr'.trans_le (hbi.trans (bandRow_lt hd hN i).le)
  refine ⟨0,hN,unread_of_missing (grid_mem.mpr ⟨hrN,hN⟩) ?_⟩
  intro x hx he
  have he' : bandRow d x = r := congrArg Prod.fst he
  have := (row_exposed hd hN (hF hx)).1
  omega


theorem earlier_subset_oldOf (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) : earlier d w (bandRow d i) ⊆ oldOf w i := by
  intro j hj
  have hg := earlier_gap hd hN hj
  refine mem_sdiff.mpr ⟨earlier_mem_past ((Nat.le_add_right _ _).trans_lt hg), ?_⟩
  exact fun h => (not_le.mpr hg) (mem_filter.mp h).2

theorem row_reveal_subset_oldOf (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (T ∩ rowPrefix d w i) \ retainedWindow T w i ⊆ oldOf w i := by
  intro j hj
  obtain ⟨h,h'⟩ := mem_sdiff.mp hj
  obtain ⟨ht,hp⟩ := mem_inter.mp h
  exact mem_sdiff.mpr ⟨rowPrefix_subset_pastOf hd hN w i hp,
    fun h => h' (mem_inter.mpr ⟨ht,h⟩)⟩

/-- Once the mask outside Y is fixed, losses in Y do not affect the
conditioning set of the block-order comparison. -/
theorem blockPrefix_split_mask (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (w : ℕ) (i : Site L) (S : Finset (Site L)) :
    (univ \ S) ∩ blockPrefix d w i =
      (univ \ (S \ earlier d w (bandRow d i))) ∩ blockPrefix d w i := by
  ext j
  by_cases hj : j ∈ blockPrefix d w i
  · have hy : j ∉ earlier d w (bandRow d i) :=
      fun h => disjoint_left.mp (disjoint_earlier_blockPrefix hd hN w i) h hj
    simp [hj,hy]
  · simp [hj]

end

end Paper.Seeded.BandGeometry
