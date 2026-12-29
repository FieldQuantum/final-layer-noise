import Unconditional.LightCone
import FinalLayer.JointPair

/-! Concrete cell and block partition of the `L × L` open grid.
For depth `d ≥ 1`, sets `K = ceil(d^(1/4))`, `N = floor(L / (20 d K))`,
and partitions each axis `[0, L)` into `N * K` balanced cells of side
length in `[20 d, 40 d]` (whenever `1 ≤ N`), grouped into `K × K` blocks
in `grid N`. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real
noncomputable section

/-! ### 1. Integer ceiling fourth root `K = blockSide d` -/

/-- Smallest positive integer `K` with `d ≤ K^4`. -/
def blockSide (d : ℕ) : ℕ :=
  Nat.find (⟨d + 1, by
    constructor
    · omega
    · have h1 : 1 ≤ d + 1 := by omega
      have h2 : d + 1 ≤ (d + 1) ^ 4 := le_self_pow₀ h1 (by decide)
      omega⟩ : ∃ K : ℕ, 1 ≤ K ∧ d ≤ K ^ 4)

theorem blockSide_pos (d : ℕ) : 1 ≤ blockSide d :=
  (Nat.find_spec (p := fun K => 1 ≤ K ∧ d ≤ K ^ 4) _).1

theorem blockSide_pow_ge (d : ℕ) : d ≤ (blockSide d) ^ 4 :=
  (Nat.find_spec (p := fun K => 1 ≤ K ∧ d ≤ K ^ 4) _).2

theorem blockSide_pred_pow_lt {d : ℕ} (hd : 1 ≤ d) : (blockSide d - 1) ^ 4 < d := by
  have hpos := blockSide_pos d
  by_cases h1 : blockSide d = 1
  · simp [h1]; omega
  · have hlt : blockSide d - 1 < blockSide d := by omega
    have hnot := Nat.find_min (p := fun K => 1 ≤ K ∧ d ≤ K ^ 4) _ hlt
    by_contra hge
    exact hnot ⟨by omega, by omega⟩

theorem blockSide_le_succ (d : ℕ) : blockSide d ≤ d + 1 :=
  Nat.find_min' _ ⟨by omega, by
    have h := le_self_pow₀ (show 1 ≤ d + 1 by omega) (show (4 : ℕ) ≠ 0 by decide)
    omega⟩

theorem blockSide_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : blockSide d₁ ≤ blockSide d₂ :=
  Nat.find_min' _ ⟨blockSide_pos d₂, h.trans (blockSide_pow_ge d₂)⟩

theorem blockSide_ge_of_pow_lt {d m : ℕ} (hm : m ^ 4 < d) : m + 1 ≤ blockSide d := by
  by_contra h
  have hle : blockSide d ≤ m := by omega
  have hp : (blockSide d) ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hle 4
  have hg := blockSide_pow_ge d
  omega

/-- Number of coarse blocks per axis. -/
def numBlocks (L d : ℕ) : ℕ := L / (20 * d * blockSide d)

/-- Total number of fine cells per axis. -/
def numCells (L d : ℕ) : ℕ := numBlocks L d * blockSide d

/-! ### 2. Balanced 1D partition of `[0, L)` into `M` intervals -/

/-- Starting index of interval `c` in the balanced partition of `[0, L)` into `M` parts. -/
def partStart (L M c : ℕ) : ℕ := c * (L / M) + min c (L % M)

/-- Interval index of coordinate `x < L` in the balanced partition into `M` parts. -/
def partIdx (L M x : ℕ) : ℕ :=
  let q := L / M
  let r := L % M
  if x < r * (q + 1) then x / (q + 1) else r + (x - r * (q + 1)) / q

theorem partStart_zero (L M : ℕ) : partStart L M 0 = 0 := by simp [partStart]

theorem partStart_end {L M : ℕ} (hM : 0 < M) : partStart L M M = L := by
  simp only [partStart, min_eq_right (Nat.mod_lt L hM).le]
  exact Nat.div_add_mod L M

theorem partStart_step (L M c : ℕ) :
    partStart L M (c + 1) = partStart L M c + (L / M) + (if c < L % M then 1 else 0) := by
  simp only [partStart]
  by_cases h : c < L % M
  · have h1 : min (c + 1) (L % M) = c + 1 := min_eq_left (by omega)
    have h2 : min c (L % M) = c := min_eq_left (by omega)
    rw [if_pos h, h1, h2]; ring
  · have h1 : min (c + 1) (L % M) = L % M := min_eq_right (by omega)
    have h2 : min c (L % M) = L % M := min_eq_right (by omega)
    rw [if_neg h, h1, h2]; ring

theorem partStart_mono {L M c₁ c₂ : ℕ} (h : c₁ ≤ c₂) : partStart L M c₁ ≤ partStart L M c₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [partStart_step]; exact ih.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem partStart_add_ge {L M c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    partStart L M c₁ + (c₂ - c₁) * (L / M) ≤ partStart L M c₂ := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    rw [partStart_step]
    have hsub : m + 1 - c₁ = (m - c₁) + 1 := Nat.succ_sub hm
    rw [hsub, add_mul, one_mul]; split_ifs <;> linarith

theorem partStart_add_le {L M c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    partStart L M c₂ ≤ partStart L M c₁ + (c₂ - c₁) * (L / M + 1) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    rw [partStart_step]
    have hsub : m + 1 - c₁ = (m - c₁) + 1 := Nat.succ_sub hm
    rw [hsub, add_mul, one_mul]
    split_ifs <;> linarith

theorem partIdx_lt {L M x : ℕ} (hM : 0 < M) (hML : M ≤ L) (hx : x < L) :
    partIdx L M x < M := by
  have hq : 0 < L / M := Nat.div_pos hML hM
  have hr : L % M < M := Nat.mod_lt L hM
  have hdm : M * (L / M) + L % M = L := Nat.div_add_mod L M
  simp only [partIdx]
  split_ifs with h
  · have ht : x / (L / M + 1) < L % M :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
    omega
  · have hdiff : x - L % M * (L / M + 1) < (M - L % M) * (L / M) := by
      have h1 : L % M * (L / M + 1) + (M - L % M) * (L / M) = L := by
        zify [hr.le] at hdm ⊢; linarith
      omega
    have hdiv : (x - L % M * (L / M + 1)) / (L / M) < M - L % M :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm (L / M)])
    omega

theorem partStart_le_iff {L M x c : ℕ} (hM : 0 < M) (hML : M ≤ L) (_hx : x < L) (_hc : c < M) :
    (partStart L M c ≤ x ∧ x < partStart L M (c + 1)) ↔ partIdx L M x = c := by
  have hq : 0 < L / M := Nat.div_pos hML hM
  have hq1 : 0 < L / M + 1 := by omega
  have hr : L % M < M := Nat.mod_lt L hM
  have hdm : M * (L / M) + L % M = L := Nat.div_add_mod L M
  have hmem : partStart L M (partIdx L M x) ≤ x ∧ x < partStart L M (partIdx L M x + 1) := by
    simp only [partIdx]
    split_ifs with h
    · set t := x / (L / M + 1)
      have ht : t < L % M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
      rw [partStart_step, if_pos ht]
      simp only [partStart, min_eq_left ht.le]
      have h1 : (L / M + 1) * t ≤ x := Nat.mul_div_le x (L / M + 1)
      have h2 : x < (L / M + 1) * (t + 1) := by
        have ha : (L / M + 1) * t + x % (L / M + 1) = x := Nat.div_add_mod x (L / M + 1)
        have hb := Nat.mod_lt x hq1
        linarith
      constructor <;> linarith
    · set y := x - L % M * (L / M + 1)
      set t := y / (L / M)
      have hge : ¬ (L % M + t < L % M) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      rw [partStart_step, if_neg hge]
      simp only [partStart, min_eq_right (Nat.le_add_right (L % M) t)]
      have h1 : (L / M) * t ≤ y := Nat.mul_div_le y (L / M)
      have h2 : y < (L / M) * (t + 1) := by
        have ha : (L / M) * t + y % (L / M) = y := Nat.div_add_mod y (L / M)
        have hb := Nat.mod_lt y hq
        linarith
      have hle_x : L % M * (L / M + 1) ≤ x := Nat.le_of_not_lt h
      have hy_eq : L % M * (L / M + 1) + y = x := Nat.add_sub_cancel' hle_x
      constructor <;> linarith
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (partIdx L M x) c with hlt | heq | hgt
    · have := partStart_mono (L := L) (M := M) (show partIdx L M x + 1 ≤ c by omega)
      omega
    · exact heq
    · have := partStart_mono (L := L) (M := M) (show c + 1 ≤ partIdx L M x by omega)
      omega
  · rintro rfl; exact hmem

theorem partIdx_mono {L M x y : ℕ} (hM : 0 < M) (hML : M ≤ L) (hxy : x ≤ y) (hy : y < L) :
    partIdx L M x ≤ partIdx L M y := by
  have hx : x < L := hxy.trans_lt hy
  have h1 := (partStart_le_iff hM hML hx (partIdx_lt hM hML hx)).mpr rfl
  have h2 := (partStart_le_iff hM hML hy (partIdx_lt hM hML hy)).mpr rfl
  by_contra h
  have := partStart_mono (L := L) (M := M) (show partIdx L M y + 1 ≤ partIdx L M x by omega)
  omega

theorem partIdx_dist_ge {L M x y : ℕ} (hM : 0 < M) (hML : M ≤ L) (hx : x < L) (hy : y < L)
    (hgap : partIdx L M x + 1 < partIdx L M y) :
    x + (partIdx L M y - partIdx L M x - 1) * (L / M) < y := by
  have h1 := (partStart_le_iff hM hML hx (partIdx_lt hM hML hx)).mpr rfl
  have h2 := (partStart_le_iff hM hML hy (partIdx_lt hM hML hy)).mpr rfl
  have h3 := partStart_add_ge (L := L) (M := M) (show partIdx L M x + 1 ≤ partIdx L M y by omega)
  have hsub : partIdx L M y - (partIdx L M x + 1) = partIdx L M y - partIdx L M x - 1 := by omega
  rw [hsub] at h3
  omega

/-! ### 3. Concrete cell and block geometry on `Site L` -/

theorem numBlocks_pos {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) :
    1 ≤ numBlocks L d :=
  Nat.div_pos hL (by have := blockSide_pos d; positivity)

theorem numCells_pos {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) :
    0 < numCells L d :=
  Nat.mul_pos (numBlocks_pos hd hL) (blockSide_pos d)

theorem cellWidth_bounds {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) :
    20 * d ≤ L / numCells L d ∧ L / numCells L d < 40 * d := by
  set K := blockSide d
  set N := numBlocks L d
  set M := numCells L d
  have hK : 1 ≤ K := blockSide_pos d
  have hN : 1 ≤ N := numBlocks_pos hd hL
  have hM : 0 < M := Nat.mul_pos hN hK
  have hstep : 0 < 20 * d * K := by positivity
  have hlo : 20 * d * K * N ≤ L := Nat.mul_div_le L (20 * d * K)
  have hhi : L < 20 * d * K * (N + 1) := by
    have h1 : 20 * d * K * N + L % (20 * d * K) = L := Nat.div_add_mod L (20 * d * K)
    have h2 := Nat.mod_lt L hstep
    linarith
  constructor
  · exact Nat.le_div_iff_mul_le hM |>.mpr (by change 20 * d * (N * K) ≤ L; linarith)
  · apply Nat.div_lt_of_lt_mul
    change L < N * K * (40 * d)
    have hN2 : N + 1 ≤ 2 * N := by omega
    have hmul : 20 * d * K * (N + 1) ≤ 20 * d * K * (2 * N) := Nat.mul_le_mul_left _ hN2
    linarith

theorem numCells_le_L {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) :
    numCells L d ≤ L := by
  have hM := numCells_pos hd hL
  have hq := (cellWidth_bounds hd hL).1
  have hmul : 20 * d * numCells L d ≤ L := (Nat.le_div_iff_mul_le hM).mp hq
  nlinarith

theorem cellStart_step_bounds {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) (c : ℕ) :
    20 * d ≤ partStart L (numCells L d) (c + 1) - partStart L (numCells L d) c ∧
    partStart L (numCells L d) (c + 1) - partStart L (numCells L d) c ≤ 40 * d := by
  rw [partStart_step]
  have ⟨h1, h2⟩ := cellWidth_bounds hd hL
  split_ifs <;> omega

def siteCell (L d : ℕ) (x : Site L) : Point :=
  (partIdx L (numCells L d) x.1.1, partIdx L (numCells L d) x.2.1)

def siteBlock (L d : ℕ) (x : Site L) : Point :=
  ((siteCell L d x).1 / blockSide d, (siteCell L d x).2 / blockSide d)

theorem siteCell_mem_grid {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) (x : Site L) :
    siteCell L d x ∈ grid (numCells L d) :=
  grid_mem.mpr ⟨partIdx_lt (numCells_pos hd hL) (numCells_le_L hd hL) x.1.2,
    partIdx_lt (numCells_pos hd hL) (numCells_le_L hd hL) x.2.2⟩

theorem siteBlock_mem_grid {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) (x : Site L) :
    siteBlock L d x ∈ grid (numBlocks L d) := by
  have ⟨h1, h2⟩ := grid_mem.mp (siteCell_mem_grid hd hL x)
  rw [numCells] at h1 h2
  have hK : 0 < blockSide d := blockSide_pos d
  exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
    Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩

theorem dist_of_cell_gap {L d g : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {x y : Site L} (hg : 1 ≤ g)
    (h : (siteCell L d x).1 + g < (siteCell L d y).1 ∨
         (siteCell L d y).1 + g < (siteCell L d x).1 ∨
         (siteCell L d x).2 + g < (siteCell L d y).2 ∨
         (siteCell L d y).2 + g < (siteCell L d x).2) :
    g * (20 * d) < siteDist x y := by
  have hM := numCells_pos hd hL
  have hML := numCells_le_L hd hL
  have hq := (cellWidth_bounds hd hL).1
  simp only [siteDist]
  have aux : ∀ a b : ℕ, a < L → b < L → partIdx L (numCells L d) a + g < partIdx L (numCells L d) b →
      g * (20 * d) < Int.natAbs ((a : ℤ) - b) := by
    intro a b ha hb hlt
    have hd1 := partIdx_dist_ge hM hML ha hb (by omega)
    have hmul : g * (20 * d) ≤ (partIdx L (numCells L d) b - partIdx L (numCells L d) a - 1) *
        (L / numCells L d) := Nat.mul_le_mul (by omega) hq
    have hab : a + g * (20 * d) < b := by omega
    omega
  rcases h with h | h | h | h
  · exact (aux x.1.1 y.1.1 x.1.2 y.1.2 h).trans_le (Nat.le_add_right _ _)
  · rw [← Int.natAbs_neg ((x.1.1 : ℤ) - y.1.1), neg_sub]
    exact (aux y.1.1 x.1.1 y.1.2 x.1.2 h).trans_le (Nat.le_add_right _ _)
  · exact (aux x.2.1 y.2.1 x.2.2 y.2.2 h).trans_le (Nat.le_add_left _ _)
  · rw [← Int.natAbs_neg ((x.2.1 : ℤ) - y.2.1), neg_sub]
    exact (aux y.2.1 x.2.1 y.2.2 x.2.2 h).trans_le (Nat.le_add_left _ _)

theorem dist_of_block_not_touch {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {x y : Site L} (ht : ¬ touch (siteBlock L d x) (siteBlock L d y)) :
    2 * d < siteDist x y := by
  have hK : 1 ≤ blockSide d := blockSide_pos d
  unfold touch siteBlock at ht
  have div_gap : ∀ a b : ℕ, a / blockSide d + 2 ≤ b / blockSide d →
      a + blockSide d < b := by
    intro a b h
    have h1 := Nat.div_add_mod a (blockSide d)
    have h2 := Nat.mod_lt a hK
    have h3 := Nat.mul_div_le b (blockSide d)
    nlinarith
  have hgap : (siteCell L d x).1 + 1 < (siteCell L d y).1 ∨
      (siteCell L d y).1 + 1 < (siteCell L d x).1 ∨
      (siteCell L d x).2 + 1 < (siteCell L d y).2 ∨
      (siteCell L d y).2 + 1 < (siteCell L d x).2 := by
    by_contra h
    push_neg at h
    apply ht
    have hle : ∀ a b : ℕ, b ≤ a + 1 → b / blockSide d ≤ a / blockSide d + 1 := by
      intro a b hab
      by_contra hgt
      have := div_gap a b (by omega)
      omega
    exact ⟨hle _ _ h.2.1, hle _ _ h.1, hle _ _ h.2.2.2, hle _ _ h.2.2.1⟩
  have := dist_of_cell_gap (g := 1) hd hL le_rfl hgap
  omega

/-- Concrete `LocalMoments` for any subset `I ⊆ Site L` under `siteBlock`. -/
theorem circuitWalsh_block_localMoments {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (u : CircuitSpace L d) :
    LocalMoments (siteBlock L d) (walsh (circuitBorn u)) :=
  circuitWalsh_localMoments u (siteBlock L d) (fun _ _ ht => dist_of_block_not_touch hd hL ht)

/-- Set of physical sites in cell `c`. -/
def cellSites (L d : ℕ) (c : Point) : Finset (Site L) :=
  univ.filter fun x => siteCell L d x = c

/-- Set of physical sites in block `v`. -/
def blockSites (L d : ℕ) (v : Point) : Finset (Site L) :=
  univ.filter fun x => siteBlock L d x = v

/-- Set of cells belonging to block `v`. -/
def blockCells (d : ℕ) (v : Point) : Finset Point :=
  (Ico (v.1 * blockSide d) ((v.1 + 1) * blockSide d)) ×ˢ
    (Ico (v.2 * blockSide d) ((v.2 + 1) * blockSide d))

/-- Physical rectangle of sites corresponding to cell-coordinate box `[ax, bx) × [ay, by)`. -/
def cellRect (L d ax bx ay by_ : ℕ) : Finset (Site L) :=
  univ.filter fun x =>
    ax ≤ (siteCell L d x).1 ∧ (siteCell L d x).1 < bx ∧
    ay ≤ (siteCell L d x).2 ∧ (siteCell L d x).2 < by_

/-- Pixel-coordinate description of `cellRect`. -/
theorem mem_cellRect_iff {L d ax bx ay by_ : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d) (x : Site L) :
    x ∈ cellRect L d ax bx ay by_ ↔
      partStart L (numCells L d) ax ≤ x.1.1 ∧ x.1.1 < partStart L (numCells L d) bx ∧
      partStart L (numCells L d) ay ≤ x.2.1 ∧ x.2.1 < partStart L (numCells L d) by_ := by
  have hM := numCells_pos hd hL
  have hML := numCells_le_L hd hL
  have axis_iff : ∀ (z a b : ℕ), z < L → b ≤ numCells L d →
      ((a ≤ partIdx L (numCells L d) z ∧ partIdx L (numCells L d) z < b) ↔
       (partStart L (numCells L d) a ≤ z ∧ z < partStart L (numCells L d) b)) := by
    intro z a b hz hb
    have hi := partIdx_lt hM hML hz
    have hmem := (partStart_le_iff hM hML hz hi).mpr rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(partStart_mono h1).trans hmem.1, hmem.2.trans_le (partStart_mono h2)⟩
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have := partStart_mono (L := L) (M := numCells L d)
          (show partIdx L (numCells L d) z + 1 ≤ a by omega)
        omega
      · by_contra hge
        have := partStart_mono (L := L) (M := numCells L d)
          (show b ≤ partIdx L (numCells L d) z by omega)
        omega
  simp only [cellRect, mem_filter, mem_univ, true_and, siteCell]
  have hx := axis_iff x.1.1 ax bx x.1.2 hbx
  have hy := axis_iff x.2.1 ay by_ x.2.2 hby
  tauto

theorem cellSites_eq_cellRect (L d : ℕ) (c : Point) :
    cellSites L d c = cellRect L d c.1 (c.1 + 1) c.2 (c.2 + 1) := by
  ext x; simp only [cellSites, cellRect, mem_filter, mem_univ, true_and, Prod.ext_iff]
  omega

theorem blockSites_eq_cellRect {L d : ℕ} (v : Point) :
    blockSites L d v = cellRect L d
      (v.1 * blockSide d) ((v.1 + 1) * blockSide d)
      (v.2 * blockSide d) ((v.2 + 1) * blockSide d) := by
  have hK : 0 < blockSide d := blockSide_pos d
  ext x
  simp only [blockSites, cellRect, mem_filter, mem_univ, true_and, siteBlock, Prod.ext_iff]
  have aux : ∀ a b : ℕ, a / blockSide d = b ↔ b * blockSide d ≤ a ∧ a < (b + 1) * blockSide d := by
    intro a b
    constructor
    · intro h; subst h
      have h1 := Nat.div_add_mod a (blockSide d)
      have h2 := Nat.mod_lt a hK
      have hcomm : a / blockSide d * blockSide d = blockSide d * (a / blockSide d) := mul_comm _ _
      constructor
      · rw [hcomm]; exact Nat.le.intro h1
      · rw [add_mul, one_mul, hcomm]; exact Nat.add_lt_add_left h2 _ |> fun h => by rwa [h1] at h
    · rintro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 h2
  rw [aux, aux]
  tauto

theorem cellRect_card_eq {L d ax bx ay by_ : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d) :
    (cellRect L d ax bx ay by_).card =
      (partStart L (numCells L d) bx - partStart L (numCells L d) ax) *
      (partStart L (numCells L d) by_ - partStart L (numCells L d) ay) := by
  have hM := numCells_pos hd hL
  let X := Ico (partStart L (numCells L d) ax) (partStart L (numCells L d) bx)
  let Y := Ico (partStart L (numCells L d) ay) (partStart L (numCells L d) by_)
  have hbij : (cellRect L d ax bx ay by_).card = (X ×ˢ Y).card := by
    refine Finset.card_bij (fun x _ => (x.1.1, x.2.1)) ?_ ?_ ?_
    · intro x hx
      rw [mem_cellRect_iff hd hL hbx hby] at hx
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨hx.1, hx.2.1⟩, mem_Ico.mpr ⟨hx.2.2.1, hx.2.2.2⟩⟩
    · intro x _ y _ hxy
      exact Prod.ext (Fin.ext (congrArg Prod.fst hxy)) (Fin.ext (congrArg Prod.snd hxy))
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      rw [mem_Ico] at ha hb
      have hL1 : partStart L (numCells L d) bx ≤ L :=
        (partStart_mono hbx).trans_eq (partStart_end hM)
      have hL2 : partStart L (numCells L d) by_ ≤ L :=
        (partStart_mono hby).trans_eq (partStart_end hM)
      exact ⟨(⟨a, ha.2.trans_le hL1⟩, ⟨b, hb.2.trans_le hL2⟩),
        (mem_cellRect_iff hd hL hbx hby _).mpr ⟨ha.1, ha.2, hb.1, hb.2⟩, rfl⟩
  rw [hbij, card_product, Nat.card_Ico, Nat.card_Ico]

theorem blockSites_card_bounds {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {v : Point} (hv : v ∈ grid (numBlocks L d)) :
    (20 * d * blockSide d) ^ 2 ≤ (blockSites L d v).card ∧
    (blockSites L d v).card ≤ (40 * d * blockSide d) ^ 2 := by
  rcases grid_mem.mp hv with ⟨hv1, hv2⟩
  set K := blockSide d
  have hbx : (v.1 + 1) * K ≤ numCells L d := Nat.mul_le_mul_right K hv1
  have hby : (v.2 + 1) * K ≤ numCells L d := Nat.mul_le_mul_right K hv2
  rw [blockSites_eq_cellRect, cellRect_card_eq hd hL hbx hby]
  have ⟨hq1, hq2⟩ := cellWidth_bounds hd hL
  have hspan : ∀ t : ℕ, 20 * d * K ≤
        partStart L (numCells L d) ((t + 1) * K) - partStart L (numCells L d) (t * K) ∧
      partStart L (numCells L d) ((t + 1) * K) - partStart L (numCells L d) (t * K) ≤
        40 * d * K := by
    intro t
    have hle : t * K ≤ (t + 1) * K := by nlinarith
    have hsub : (t + 1) * K - t * K = K := by rw [add_mul, one_mul]; omega
    have ha := partStart_add_ge (L := L) (M := numCells L d) hle
    have hb := partStart_add_le (L := L) (M := numCells L d) hle
    rw [hsub] at ha hb
    have hq2' : L / numCells L d + 1 ≤ 40 * d := by omega
    have hmul1 : K * (20 * d) ≤ K * (L / numCells L d) := Nat.mul_le_mul_left K hq1
    have hmul2 : K * (L / numCells L d + 1) ≤ K * (40 * d) := Nat.mul_le_mul_left K hq2'
    constructor
    · have : partStart L (numCells L d) (t * K) + 20 * d * K ≤
          partStart L (numCells L d) ((t + 1) * K) := by linarith
      exact Nat.le_sub_of_add_le' this
    · exact Nat.sub_le_of_le_add (by linarith)
  have ⟨a1, a2⟩ := hspan v.1
  have ⟨b1, b2⟩ := hspan v.2
  rw [sq, sq]
  exact ⟨Nat.mul_le_mul a1 b1, Nat.mul_le_mul a2 b2⟩

theorem cellSites_nonempty {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {c : Point} (hc : c ∈ grid (numCells L d)) : (cellSites L d c).Nonempty := by
  rcases grid_mem.mp hc with ⟨hc1, hc2⟩
  rw [← card_pos, cellSites_eq_cellRect, cellRect_card_eq hd hL hc1 hc2]
  have ⟨a1, _⟩ := cellStart_step_bounds hd hL c.1
  have ⟨b1, _⟩ := cellStart_step_bounds hd hL c.2
  exact Nat.mul_pos (Nat.lt_of_lt_of_le (by omega) a1) (Nat.lt_of_lt_of_le (by omega) b1)

theorem cellSites_disjoint {L d : ℕ} {c₁ c₂ : Point} (h : c₁ ≠ c₂) :
    Disjoint (cellSites L d c₁) (cellSites L d c₂) :=
  disjoint_left.mpr fun _ h1 h2 => h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

/-! ### 4. Scaling inequalities for `sampling_of_regions` -/

theorem grid_scaling_bounds {L d w : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L) (hw : w ≤ L) :
    let N := numBlocks L d
    let n := L * L
    let D : ℝ := ((40 * d * blockSide d : ℕ) : ℝ) ^ 2
    1 ≤ (n : ℝ) ∧ (N : ℝ) ^ 2 ≤ n ∧ (w : ℝ) ≤ D * N ∧ (n : ℝ) ≤ D * (N : ℝ) ^ 2 := by
  intro N n D
  have hK := blockSide_pos d
  have hN : 1 ≤ N := numBlocks_pos hd hL
  have hstep : 1 ≤ 20 * d * blockSide d := by nlinarith
  have hNL : N ≤ L := Nat.div_le_self L _
  have hL_hi : L < 40 * d * blockSide d * N := by
    have h1 := Nat.div_add_mod L (20 * d * blockSide d)
    have h2 := Nat.mod_lt L (show 0 < 20 * d * blockSide d by positivity)
    have hN2 : N + 1 ≤ 2 * N := by omega
    change 20 * d * blockSide d * N + L % (20 * d * blockSide d) = L at h1
    nlinarith
  have h1 : 1 ≤ n := Nat.mul_pos (by nlinarith) (by nlinarith)
  have h2 : N ^ 2 ≤ n := by rw [sq]; exact Nat.mul_le_mul hNL hNL
  have hD1 : 1 ≤ 40 * d * blockSide d := by nlinarith
  have h3 : w ≤ (40 * d * blockSide d) ^ 2 * N := by nlinarith
  have h4 : n ≤ (40 * d * blockSide d) ^ 2 * N ^ 2 := by
    change L * L ≤ _
    have := Nat.mul_le_mul hL_hi.le hL_hi.le
    linarith [show 40 * d * blockSide d * N * (40 * d * blockSide d * N) =
      (40 * d * blockSide d) ^ 2 * N ^ 2 by ring]
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_, ?_⟩
  · dsimp only [D]; exact_mod_cast h3
  · dsimp only [D]; exact_mod_cast h4

/-- Row-distance-to-block-distance lower bound for `RegionalHistory`. -/
theorem block_row_span_ge {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {x y : Site L} {w : ℕ} (hgap : y.2.1 + w ≤ x.2.1) :
    (w : ℝ) / ((40 * d * blockSide d : ℕ) : ℝ) - 1 ≤
      ((siteBlock L d x).2 - (siteBlock L d y).2 : ℕ) := by
  set K := blockSide d
  have hK : 1 ≤ K := blockSide_pos d
  have hM := numCells_pos hd hL
  have hML := numCells_le_L hd hL
  have ⟨_, hq2⟩ := cellWidth_bounds hd hL
  have hby := (partStart_le_iff hM hML y.2.2 (partIdx_lt hM hML y.2.2)).mpr rfl
  have hbx := (partStart_le_iff hM hML x.2.2 (partIdx_lt hM hML x.2.2)).mpr rfl
  have hmono : partIdx L (numCells L d) y.2.1 ≤ partIdx L (numCells L d) x.2.1 :=
    partIdx_mono hM hML (by omega) x.2.2
  have hbmono : (siteBlock L d y).2 ≤ (siteBlock L d x).2 :=
    Nat.div_le_div_right hmono
  have hc_hi : partIdx L (numCells L d) x.2.1 + 1 ≤ ((siteBlock L d x).2 + 1) * K := by
    change _ ≤ (partIdx L (numCells L d) x.2.1 / K + 1) * K
    have := Nat.div_add_mod (partIdx L (numCells L d) x.2.1) K
    have := Nat.mod_lt (partIdx L (numCells L d) x.2.1) hK
    nlinarith
  have hc_lo : (siteBlock L d y).2 * K ≤ partIdx L (numCells L d) y.2.1 := by
    change (partIdx L (numCells L d) y.2.1 / K) * K ≤ _
    rw [mul_comm]; exact Nat.mul_div_le (partIdx L (numCells L d) y.2.1) K
  have hpx : x.2.1 < partStart L (numCells L d) (((siteBlock L d x).2 + 1) * K) :=
    hbx.2.trans_le (partStart_mono hc_hi)
  have hpy : partStart L (numCells L d) ((siteBlock L d y).2 * K) ≤ y.2.1 :=
    (partStart_mono hc_lo).trans hby.1
  have hle_blk : (siteBlock L d y).2 * K ≤ ((siteBlock L d x).2 + 1) * K :=
    Nat.mul_le_mul_right K (by omega)
  have hdiff := partStart_add_le (L := L) (M := numCells L d) hle_blk
  have hsub : ((siteBlock L d x).2 + 1) * K - (siteBlock L d y).2 * K =
      ((siteBlock L d x).2 - (siteBlock L d y).2 + 1) * K := by
    rw [← Nat.sub_mul]
    congr 1; omega
  rw [hsub] at hdiff
  have hw_le : w ≤ ((siteBlock L d x).2 - (siteBlock L d y).2 + 1) * (40 * d * K) := by
    have hq2' : L / numCells L d + 1 ≤ 40 * d := by omega
    have hmul : ((siteBlock L d x).2 - (siteBlock L d y).2 + 1) * K * (L / numCells L d + 1) ≤
        ((siteBlock L d x).2 - (siteBlock L d y).2 + 1) * K * (40 * d) :=
      Nat.mul_le_mul_left _ hq2'
    have hrearr : ((siteBlock L d x).2 - (siteBlock L d y).2 + 1) * K * (40 * d) =
        ((siteBlock L d x).2 - (siteBlock L d y).2 + 1) * (40 * d * K) := by ring
    omega
  have hw_r : (w : ℝ) ≤ (((siteBlock L d x).2 - (siteBlock L d y).2 : ℕ) + 1) *
      ((40 * d * K : ℕ) : ℝ) := by exact_mod_cast hw_le
  have hpos : (0 : ℝ) < ((40 * d * K : ℕ) : ℝ) := by positivity
  rw [sub_le_iff_le_add]
  exact (div_le_iff₀ hpos).mpr hw_r

end
end FinalLayer.Repaired
