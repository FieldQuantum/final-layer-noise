import Paper.DepthGeometryGridBounds
import Paper.CoarseGrid
import Paper.Sampler

/-!
# Physical groups for the arbitrary-schedule argument (SM S11)

A partition may use different cuts along the two axes. The only dimensional
requirements for the two subsequent chain rules are positive integer widths
and a common upper bound D. Grouping K consecutive cells preserves the
half-open convention and bounds the resulting widths by K(ℓ+3).
-/

set_option autoImplicit false
namespace Paper.GroupOrder
open Finset FinalLayer Paper.Circuit
open Paper.CoarseGrid (natDist)
noncomputable section

/-- A square grid of groups covering the physical square. The first coordinate
uses the `true` cuts. Indices of sites, groups and boundaries are zero based. -/
structure Partition (L N D : ℕ) where
  cut : Bool → ℕ → ℕ
  loc : Bool → ℕ → ℕ
  positive : 1 ≤ D
  start : ∀ b, cut b 0 = 0
  finish : ∀ b, cut b N = L
  width : ∀ b i, i < N → cut b i + 1 ≤ cut b (i+1) ∧ cut b (i+1) ≤ cut b i + D
  locate : ∀ b i, i < L →
    loc b i < N ∧ cut b (loc b i) ≤ i ∧ i < cut b (loc b i + 1)

variable {L M N D K ℓ : ℕ}

/-- Take K consecutive cells per group, with K = three block widths in S11. -/
def ofCells (P : DepthGeometry.Partition L M ℓ) (hM : M = N*K)
    (hK : 0 < K) (hℓ : 0 < ℓ) : Partition L N (K*(ℓ+3)) where
  cut b i := P.cut b (i*K)
  loc b i := P.loc b i / K
  positive := Nat.mul_pos hK (by omega)
  start b := by simp [P.start]
  finish b := by rw [← hM, P.finish]
  width b i hi := by
    have hj : (i+1)*K ≤ M := (Nat.mul_le_mul_right K hi).trans_eq hM.symm
    have hg := P.gap b (Nat.mul_le_mul_right K (Nat.le_succ i)) hj
    rw [show (i+1)*K - i*K = K by rw [Nat.succ_mul, Nat.add_sub_cancel_left]] at hg
    exact ⟨(Nat.add_le_add_left (Nat.mul_pos hK hℓ) _).trans hg.1, hg.2⟩
  locate b i hi := by
    obtain ⟨hm, hl, hu⟩ := P.locate b i hi
    have hn : P.loc b i / K < N := (Nat.div_lt_iff_lt_mul hK).mpr (hm.trans_eq hM)
    have hcut : (P.loc b i / K + 1)*K ≤ M := (Nat.mul_le_mul_right K hn).trans_eq hM.symm
    have hu' : P.loc b i + 1 ≤ (P.loc b i / K + 1)*K :=
      (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
    exact ⟨hn, (P.monotone b (Nat.div_mul_le_self _ _) hm.le).trans hl,
      hu.trans_le (P.monotone b hu' hcut)⟩

/-- Coordinates on the group grid. -/
def blockOf (P : Partition L N D) (x : Site L) : Point :=
  (P.loc true x.1.val, P.loc false x.2.val)

def blockSites (P : Partition L N D) (p : Point) : Finset (Site L) :=
  univ.filter fun x => blockOf P x = p

theorem blockOf_in_grid (P : Partition L N D) (x : Site L) : blockOf P x ∈ grid N :=
  grid_mem.mpr ⟨(P.locate true _ x.1.isLt).1, (P.locate false _ x.2.isLt).1⟩

theorem side_pos (P : Partition L N D) : 1 ≤ D := P.positive

theorem Partition.gap (P : Partition L N D) (b : Bool) {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) :
    P.cut b i + (j - i) ≤ P.cut b j ∧ P.cut b j ≤ P.cut b i + D * (j - i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have := P.width b j hj
    rw [show j+1-i = j-i+1 by omega, Nat.mul_succ]
    omega

theorem Partition.monotone (P : Partition L N D) (b : Bool) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ N) : P.cut b i ≤ P.cut b j :=
  (Nat.le_add_right _ _).trans (P.gap b h hj).1

theorem grid_bounds (P : Partition L N D) : N ≤ L ∧ L ≤ D*N := by
  simpa only [P.finish, P.start, Nat.sub_zero, Nat.zero_add] using
    P.gap true (Nat.zero_le N) le_rfl

theorem grid_nonempty (P : Partition L N D) (hbig : 12*D ≤ L) : 1 ≤ N := by
  by_contra! h
  have hl := (grid_bounds P).2
  rw [show N = 0 by omega, Nat.mul_zero] at hl
  have := P.positive
  omega

theorem Partition.loc_iff (P : Partition L N D) (b : Bool) {i j : ℕ}
    (hi : i < L) (hj : j < N) :
    P.loc b i = j ↔ P.cut b j ≤ i ∧ i < P.cut b (j+1) := by
  obtain ⟨hl,hlo,hhi⟩ := P.locate b i hi
  constructor
  · rintro rfl
    exact ⟨hlo,hhi⟩
  · rintro ⟨hu,hv⟩
    rcases lt_trichotomy (P.loc b i) j with h | h | h
    · exact (not_le_of_gt (hhi.trans_le (P.monotone b h hj.le)) hu).elim
    · exact h
    · exact (not_le_of_gt (hv.trans_le (P.monotone b h hl.le)) hlo).elim

theorem blockSites_card_bounds (P : Partition L N D) {p : Point} (hp : p ∈ grid N) :
    1 ≤ (blockSites P p).card ∧ (blockSites P p).card ≤ D^2 := by
  let R := Ico (P.cut true p.1) (P.cut true (p.1+1))
  let C := Ico (P.cut false p.2) (P.cut false (p.2+1))
  obtain ⟨hr,hc⟩ := grid_mem.mp hp
  have he : (blockSites P p).card = (R ×ˢ C).card := by
    refine Finset.card_bij (fun x _ => (x.1.val,x.2.val)) ?_ ?_ ?_
    · intro x hx
      have he := (mem_filter.mp hx).2
      exact mem_product.mpr
        ⟨mem_Ico.mpr ((P.loc_iff true x.1.isLt hr).mp (congrArg Prod.fst he)),
         mem_Ico.mpr ((P.loc_iff false x.2.isLt hc).mp (congrArg Prod.snd he))⟩
    · intro x _ y _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · intro a ha
      have h₁ := mem_Ico.mp (mem_product.mp ha).1
      have h₂ := mem_Ico.mp (mem_product.mp ha).2
      have hi := h₁.2.trans_le ((P.monotone true hr le_rfl).trans_eq (P.finish true))
      have hj := h₂.2.trans_le ((P.monotone false hc le_rfl).trans_eq (P.finish false))
      exact ⟨(⟨a.1,hi⟩,⟨a.2,hj⟩), mem_filter.mpr ⟨mem_univ _,
        Prod.ext ((P.loc_iff true hi hr).mpr h₁) ((P.loc_iff false hj hc).mpr h₂)⟩, rfl⟩
  have hw := P.width true _ hr
  have hh := P.width false _ hc
  rw [he, card_product, Nat.card_Ico, Nat.card_Ico, sq]
  exact ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩

theorem blockSites_card_le (P : Partition L N D) (p : Point) :
    (blockSites P p).card ≤ D^2 := by
  by_cases hp : p ∈ grid N
  · exact (blockSites_card_bounds P hp).2
  have he : blockSites P p = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    exact hp ((mem_filter.mp hx).2 ▸ blockOf_in_grid P x)
  rw [he, card_empty]
  exact Nat.zero_le _

/-- First row of a group, extended by the endpoint past the bottom edge. -/
def rowStart (P : Partition L N D) (k : ℕ) := P.cut true (min k N)

theorem rowStart_mono {P : Partition L N D} {a b : ℕ} (h : a ≤ b) :
    rowStart P a ≤ rowStart P b :=
  P.monotone true (min_le_min h le_rfl) (min_le_right _ _)

theorem rowStart_end (P : Partition L N D) : rowStart P N = L := by
  rw [rowStart, min_self, P.finish]

theorem rowStart_gap (P : Partition L N D) {a b : ℕ} (h : a ≤ b) :
    rowStart P b ≤ rowStart P a + D * (b - a) := by
  have hg := (P.gap true (min_le_min h (le_refl N)) (min_le_right _ _)).2
  exact hg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left D (by omega)) _)

theorem rowStart_le (P : Partition L N D) (j : ℕ) : rowStart P j ≤ D * j := by
  have hzero : rowStart P 0 = 0 := by simp [rowStart, P.start]
  simpa only [hzero, Nat.zero_add, Nat.sub_zero] using rowStart_gap P (Nat.zero_le j)

theorem site_row_interval (P : Partition L N D) (x : Site L) :
    rowStart P (blockOf P x).1 ≤ x.1.val ∧ x.1.val < rowStart P ((blockOf P x).1 + 1) := by
  obtain ⟨hh, hl, hu⟩ := P.locate true _ x.1.isLt
  simp only [rowStart, blockOf, min_eq_left hh.le, min_eq_left (Nat.succ_le_of_lt hh)]
  exact ⟨hl,hu⟩

/-- A row gap of at least w+1 implies the separation needed by the two-point
estimate on groups, with no uniformity assumption on their heights. -/
theorem row_dist_to_block_dist (P : Partition L N D) {w : ℕ} {x y : Site L}
    (hrow : w + 1 ≤ natDist x.1.val y.1.val) :
    let R := natDist (blockOf P x).1 (blockOf P y).1
    spanAtLeast (blockOf P x) (blockOf P y) R ∧ (w : ℝ) / D - 1 ≤ (R : ℝ) := by
  intro R
  have hupper (u v : Site L) :
      u.1.val < v.1.val + D * (natDist (blockOf P u).1 (blockOf P v).1 + 1) := by
    have hu := (site_row_interval P u).2
    have hv := (site_row_interval P v).1
    let i := (blockOf P v).1
    let r := natDist (blockOf P u).1 (blockOf P v).1
    have hle : (blockOf P u).1 + 1 ≤ i + (r+1) := by
      unfold i r natDist
      omega
    have h := rowStart_gap P (Nat.le_add_right i (r+1))
    rw [Nat.add_sub_cancel_left] at h
    exact (hu.trans_le (rowStart_mono hle)).trans_le
      (h.trans (Nat.add_le_add_right hv _))
  constructor
  · refine ⟨true, ?_⟩
    simp only [coord, ↓reduceIte, R, natDist]
    omega
  · have hx := hupper x y
    have hy := hupper y x
    rw [CoarseGrid.natDist_comm] at hy
    have hn : w ≤ D*(R+1) := by
      unfold R
      unfold natDist at hx hy hrow ⊢
      omega
    have hD : (0:ℝ) < D := by exact_mod_cast (show 0 < D from P.positive)
    rw [sub_le_iff_le_add, div_le_iff₀ hD, mul_comm]
    exact_mod_cast hn

end
end Paper.GroupOrder
