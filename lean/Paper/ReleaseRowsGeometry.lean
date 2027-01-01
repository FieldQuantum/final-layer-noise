import Paper.GroupAssemblyMask
import Paper.NewBandGeometry

/-!
# All complete block rows above one physical window (SM S4)

The physical sampler uses the target's own row, including when it lies
strictly inside a block row. The complete rows above that window form
an initial segment. The smaller set above the start of the target band
used in the uniform error estimate is contained in this segment.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows
open Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder
noncomputable section

variable {L N D w : ℕ}

/-- The first row of the clipped physical window. In zero-based coordinates
the complete earlier block rows have indices strictly below its block index. -/
def cutoff (w : ℕ) (i : Site L) : Site L :=
  (⟨i.1.val - w, (Nat.sub_le _ _).trans_lt i.1.isLt⟩, i.2)

/-- The number k in the physical-target experiment, before testing losses. -/
def count (G : Partition L N D) (w : ℕ) (i : Site L) : ℕ :=
  (blockOf G (cutoff w i)).1

theorem count_lt (G : Partition L N D) (w : ℕ) (i : Site L) :
    count G w i < N := (grid_mem.mp (blockOf_in_grid G (cutoff w i))).1

theorem cut_iff (G : Partition L N D) (w : ℕ) (i : Site L) (j : ℕ) :
    j < count G w i ↔ rowStart G (j+1) ≤ i.1.val - w := by
  have h := row_lt_start_iff G (cutoff w i) (j+1)
  change i.1.val - w < rowStart G (j+1) ↔ count G w i < j+1 at h
  omega

private theorem in_old (i x : Site L) (h : x.1.val < i.1.val - w) :
    x ∈ oldOf w i := by
  refine mem_sdiff.mpr ⟨?_,fun hx => ?_⟩
  · simp only [pastOf,mem_filter,mem_univ,true_and,rowMajor,Equiv.coe_fn_symm_mk,Fin.lt_def]
    have ha := Nat.mul_le_mul_right L (show x.1.val+1 ≤ i.1.val by omega)
    rw [Nat.add_mul,one_mul] at ha
    have := x.2.isLt
    omega
  · have := (mem_filter.mp hx).2
    omega

/-- Both directions matter. A row whose last site meets or exceeds the
cut cannot qualify, even if some sites in it are strictly older. -/
theorem complete_iff (G : Partition L N D) (w : ℕ) (i : Site L) (j : ℕ) :
    j < count G w i ↔ j < N ∧ ∀ c < N, blockSites G (j,c) ⊆ oldOf w i := by
  constructor
  · intro hj
    refine ⟨hj.trans (count_lt G w i),?_⟩
    intro c _ x hx
    have he : (blockOf G x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
    have hh := (site_row_interval G x).2
    rw [he] at hh
    exact in_old i x (hh.trans_le ((cut_iff G w i j).mp hj))
  · rintro ⟨hj,h⟩
    have hu : G.cut true (j+1) ≤ G.cut true N := G.monotone true hj le_rfl
    rw [G.finish] at hu
    have hp := (G.width true j hj).1
    let x : Site L := (⟨G.cut true (j+1) - 1, by omega⟩, i.2)
    have he : (blockOf G x).1 = j := by
      apply (G.loc_iff true x.1.isLt hj).mpr
      dsimp only [x]
      omega
    have hx : x ∈ blockSites G (j,(blockOf G x).2) :=
      mem_filter.mpr ⟨mem_univ _,Prod.ext he rfl⟩
    have hh := oldOf_row_gap (h _ (grid_mem.mp (blockOf_in_grid G x)).2 hx)
    dsimp only [x] at hh
    rw [cut_iff,rowStart,min_eq_left (show j+1 ≤ N from hj)]
    omega

/-- Previous band-based proofs count a subset, even if the target
is the last site of a tall nonuniform block. -/
theorem band_subset (G : Partition L N D) (w : ℕ) (i : Site L) :
    pastRows G w (blockOf G i).1 ⊆ range (count G w i) := by
  intro j hj
  rw [mem_range,cut_iff]
  exact (mem_filter.mp hj).2.trans (Nat.sub_le_sub_right (site_row_interval G i).1 _)

/-- Late sweep only. The physical row number in SM is one-based. -/
theorem late_count (G : Partition L N D) (i : Site L) (hl : 16*D ≤ L)
    (ht : L < 2*(i.1.val+1)) (hw : 4*w ≤ L) :
    L ≤ 8*D*count G w i := by
  have hk := card_le_card (band_subset G w i)
  rw [card_range] at hk
  exact (NewBand.late G i hl ht hw).1.trans (Nat.mul_le_mul_left _ hk)

/-- Includes the entire first physical row, at every width. -/
theorem no_rows (G : Partition L N D) (i : Site L) (ht : i.1.val ≤ w) :
    count G w i = 0 := by
  have hN := count_lt G w i
  apply (G.loc_iff true (cutoff w i).1.isLt (show 0 < N by omega)).mpr
  have hp := (G.width true 0 (by omega)).1
  simp only [cutoff,Nat.sub_eq_zero_of_le ht,G.start] at hp ⊢
  omega

/-- SM's blocks V range over every column of every complete old row. -/
def blocks (G : Partition L N D) (w : ℕ) (i : Site L)
    (p : Fin (count G w i) × Fin N) : Finset (Site L) :=
  blockSites G (p.1.val,p.2.val)

theorem blocks_old (G : Partition L N D) (w : ℕ) (i : Site L)
    (p : Fin (count G w i) × Fin N) : blocks G w i p ⊆ oldOf w i :=
  ((complete_iff G w i _).mp p.1.isLt).2 _ p.2.isLt

theorem blocks_grid (G : Partition L N D) (w : ℕ) (i : Site L)
    (p : Fin (count G w i) × Fin N) : (p.1.val,p.2.val) ∈ grid N :=
  grid_mem.mpr ⟨p.1.isLt.trans (count_lt G w i),p.2.isLt⟩

theorem blocks_nonempty (G : Partition L N D) (w : ℕ) (i : Site L)
    (p : Fin (count G w i) × Fin N) : (blocks G w i p).Nonempty :=
  card_pos.mp (GroupAssembly.grid_block_pos G (blocks_grid G w i p))

theorem blocks_disjoint (G : Partition L N D) (w : ℕ) (i : Site L)
    (p q : Fin (count G w i) × Fin N) (hne : p ≠ q) :
    Disjoint (blocks G w i p) (blocks G w i q) :=
  GroupAssembly.blocks_disjoint fun he =>
    hne (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

/-- A choice of one representative from each eligible block. Its uniform
law gives independent draws with the actual (possibly unequal) sizes. -/
abbrev Picks (G : Partition L N D) (w : ℕ) (i : Site L) :=
  ∀ p, ↥(blocks G w i p)

theorem picks_nonempty (G : Partition L N D) (w : ℕ) (i : Site L) :
    Nonempty (Picks G w i) :=
  ⟨fun p => Classical.choice (blocks_nonempty G w i p).to_subtype⟩

variable {G : Partition L N D} {i : Site L}

def rep (J : Picks G w i) (p : Fin (count G w i) × Fin N) : Site L := (J p).val

theorem rep_injective (J : Picks G w i) : Function.Injective (rep J) := by
  intro p q he
  by_contra hne
  exact disjoint_left.mp (blocks_disjoint G w i p q hne)
    (J p).property (show rep J p ∈ blocks G w i q from he.symm ▸ (J q).property)

end
end Paper.ReleaseRows
