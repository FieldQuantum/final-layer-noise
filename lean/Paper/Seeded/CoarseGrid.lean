import Paper.FixedInterfaces
import Paper.Seeded.LightCone

/-!
# Concrete Coarse-Graining, SM Section III.A Rectangle Selection, and Existence of a Depth Threshold

This module constructs the concrete multi-scale geometry of SM Sections I.B and III.A
on the actual physical `L × L` lattice `Site L = Fin L × Fin L`:
1. Exact integer 4th-root ceiling `K_of_d d = ⌈d^{1/4}⌉` and block grid size
   `N_of_Ld L d = ⌊L / (20 d K)⌋`.
2. Exact balanced axis partition (`axisStart`, `axisIndex`) into `N * K` intervals of
   lengths in `[20 d, 40 d]` (differing by at most 1), yielding concrete `cellOf L d`,
   `blockOf L d`, `cellSites L d`, and `blockSites L d`.
3. Concrete separation & light-cone bridge:
   - `non_touch_blocks_dist_gt_2d`: non-touching blocks are separated by physical graph
     distance `> 2 d`, directly yielding `circuit_block_localMoments : LocalMoments (blockOf L d) (walsh (circuitBorn L d U))`.
   - `separated_5_blocks_dist_gt_2d`: 5-separated block neighborhoods are at physical
     distance `> 2 d`.
   - `row_dist_to_block_dist`: physical row separation `≥ w + 1` gives block `spanAtLeast`
     at distance `R ≥ w / (40 d K) - 1`.
4. Concrete SM Eq. (S23) defect indicator `defectBlocks` and concrete `BlockLayout`.
5. Concrete SM Section III.A rectangle selection (`select_mixed_rect` and `select_sparse_rect`
   via `FinalLayer.shell_estimate`).
6. **Asymptotic Feasibility Theorem (`exists_d0_feasibility`):**
   proves `∃ d₀, ∀ d ≥ d₀`, BOTH `StrictLayerBoxes.scale` AND `StrictBoxSchedule.depth`
   hold simultaneously in both mixed and sparse regimes.
-/

set_option autoImplicit false

namespace Paper.Seeded.CoarseGrid

open Finset Real FinalLayer Paper.Seeded.Circuit Paper.Seeded.LightCone Paper.FixedInterfaces
open scoped Classical

noncomputable section

/-- Elementary `ℕ` distance matching `Int.natAbs ((a : ℤ) - b)`. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem natDist_eq_intNatAbs (a b : ℕ) : natDist a b = Int.natAbs ((a : ℤ) - b) := by
  unfold natDist; omega

theorem natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

theorem natDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  unfold natDist; omega

/-! ## 1. Coarse Parameters `K = ⌈d^{1/4}⌉`, `N = ⌊L / (20 d K)⌋`, and Balanced Partition -/

/-- Exact integer 4th-root ceiling `K(d) = ⌈d^{1/4}⌉ = min { k ∈ ℕ | d ≤ k^4 }`. -/
def K_of_d (d : ℕ) : ℕ :=
  Nat.find (⟨d, by
    rcases d with _ | d'
    · simp
    · have h1 : 1 ≤ (d' + 1) ^ 3 := Nat.one_le_pow 3 (d' + 1) (Nat.succ_pos _)
      calc d' + 1 = (d' + 1) * 1 := (mul_one _).symm
        _ ≤ (d' + 1) * (d' + 1) ^ 3 := Nat.mul_le_mul_left _ h1
        _ = (d' + 1) ^ 4 := by ring⟩ : ∃ k : ℕ, d ≤ k ^ 4)

theorem K_of_d_pow_ge (d : ℕ) : d ≤ (K_of_d d) ^ 4 := by
  unfold K_of_d
  exact Nat.find_spec (p := fun k : ℕ => d ≤ k ^ 4) _

theorem K_of_d_le_of_le_pow {d k : ℕ} (h : d ≤ k ^ 4) : K_of_d d ≤ k := by
  unfold K_of_d
  exact Nat.find_min' (p := fun k : ℕ => d ≤ k ^ 4) _ h

theorem K_of_d_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ K_of_d d := by
  by_contra h
  have h0 : K_of_d d = 0 := by omega
  have hspec := K_of_d_pow_ge d
  rw [h0] at hspec; norm_num at hspec; omega

theorem K_of_d_pred_lt {d : ℕ} (hd : 1 ≤ d) : (K_of_d d - 1) ^ 4 < d := by
  have hpos : 0 < K_of_d d := K_of_d_pos hd
  have hlt : K_of_d d - 1 < K_of_d d := by omega
  have hnot : ¬ (d ≤ (K_of_d d - 1) ^ 4) := by
    unfold K_of_d at hlt ⊢
    exact Nat.find_min (p := fun k : ℕ => d ≤ k ^ 4) _ hlt
  omega

theorem K_of_d_sq_le_two_d {d : ℕ} (hd : 2 ≤ d) : (K_of_d d) ^ 2 ≤ 2 * d := by
  by_cases hK : K_of_d d ≤ 2
  · nlinarith
  · have hm : 2 ≤ K_of_d d - 1 := by omega
    have hlt := K_of_d_pred_lt (by omega : 1 ≤ d)
    set m := K_of_d d - 1
    have hKm : K_of_d d = m + 1 := by omega
    rw [hKm]
    have hm2 : 4 ≤ m ^ 2 := by nlinarith
    have h1 : m ^ 2 ≤ m ^ 4 := by
      have : m ^ 2 * 1 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ (by omega)
      linarith [show m ^ 2 * m ^ 2 = m ^ 4 by ring]
    have h2 : 2 * m + 1 ≤ m ^ 4 := by
      have : m ^ 2 * 4 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ hm2
      have hm2' : 2 * m + 1 ≤ 4 * m ^ 2 := by nlinarith
      linarith [show m ^ 2 * m ^ 2 = m ^ 4 by ring]
    nlinarith

theorem K_of_d_nine_sq_le {d : ℕ} (hd : 2 ≤ d) : 9 * (K_of_d d) ^ 2 ≤ 18 * d := by
  have := K_of_d_sq_le_two_d hd; omega

theorem K_of_d_gt_of_pow4_lt {d m : ℕ} (h : m ^ 4 < d) : m < K_of_d d := by
  by_contra hle
  have h1 : K_of_d d ≤ m := by omega
  have h2 : (K_of_d d) ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left h1 4
  have h3 := K_of_d_pow_ge d
  omega

/-- Number of coarse blocks per axis `N = ⌊L / (20 d K)⌋`. -/
def N_of_Ld (L d : ℕ) : ℕ := L / (20 * d * K_of_d d)

/-- Maximum number of physical sites per block `M_d = (40 d K)^2`. -/
def blockCap (d : ℕ) : ℕ := (40 * d * K_of_d d) ^ 2

/-- Start coordinate of the `j`-th balanced interval when partitioning `[0, L)` into `M` parts. -/
def axisStart (L M j : ℕ) : ℕ :=
  j * (L / M) + min j (L % M)

/-- Closed-form inverse: which balanced interval `j ∈ [0, M)` contains coordinate `x ∈ [0, L)`. -/
def axisIndex (L M x : ℕ) : ℕ :=
  let q := L / M
  let r := L % M
  if x < r * (q + 1) then x / (q + 1) else r + (x - r * (q + 1)) / q

theorem axisStart_zero (L M : ℕ) : axisStart L M 0 = 0 := by
  simp [axisStart]

theorem axisStart_end {L M : ℕ} (hM : 0 < M) : axisStart L M M = L := by
  unfold axisStart
  have hr : L % M < M := Nat.mod_lt L hM
  rw [min_eq_right hr.le, Nat.div_add_mod]

theorem axisStart_step {L M j : ℕ} :
    axisStart L M (j + 1) = axisStart L M j + (L / M + if j < L % M then 1 else 0) := by
  unfold axisStart
  split_ifs with h
  · have h1 : min j (L % M) = j := min_eq_left h.le
    have h2 : min (j + 1) (L % M) = j + 1 := min_eq_left h
    rw [h1, h2]; ring
  · have h1 : min j (L % M) = L % M := min_eq_right (by omega)
    have h2 : min (j + 1) (L % M) = L % M := min_eq_right (by omega)
    rw [h1, h2]; ring

theorem axisStart_mono {L M a b : ℕ} (hab : a ≤ b) : axisStart L M a ≤ axisStart L M b := by
  unfold axisStart
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (min_le_min_right _ hab)

theorem axisStart_gap_ge {L M a b : ℕ} (hab : a ≤ b) :
    (b - a) * (L / M) ≤ axisStart L M b - axisStart L M a := by
  unfold axisStart
  have hm : min a (L % M) ≤ min b (L % M) := min_le_min_right _ hab
  have hmul : (b - a) * (L / M) + a * (L / M) = b * (L / M) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  omega

theorem axisStart_gap_le {L M a b : ℕ} (hab : a ≤ b) :
    axisStart L M b - axisStart L M a ≤ (b - a) * (L / M + 1) := by
  unfold axisStart
  have hm : min b (L % M) ≤ min a (L % M) + (b - a) := by omega
  have hmul : (b - a) * (L / M) + a * (L / M) = b * (L / M) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  have hmul1 : (b - a) * (L / M + 1) = (b - a) * (L / M) + (b - a) := by ring
  omega

theorem axisIndex_lt {L M x : ℕ} (hM : 0 < M) (_hq : 0 < L / M) (hx : x < L) :
    axisIndex L M x < M := by
  unfold axisIndex
  dsimp only
  have hdiv : M * (L / M) + L % M = L := Nat.div_add_mod L M
  have hrm : L % M < M := Nat.mod_lt L hM
  split_ifs with h
  · have : x / (L / M + 1) < L % M := Nat.div_lt_of_lt_mul (by linarith)
    omega
  · have hrem : x - L % M * (L / M + 1) < (M - L % M) * (L / M) := by
      have h1 : (M - L % M) * (L / M) + L % M * (L / M) = M * (L / M) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hrm.le]
      have h2 : L % M * (L / M + 1) = L % M * (L / M) + L % M := by ring
      omega
    have hlt : (x - L % M * (L / M + 1)) / (L / M) < M - L % M :=
      Nat.div_lt_of_lt_mul (by linarith)
    omega

theorem axisIndex_spec {L M x : ℕ} (hM : 0 < M) (hq : 0 < L / M) (hx : x < L) :
    axisStart L M (axisIndex L M x) ≤ x ∧ x < axisStart L M (axisIndex L M x + 1) := by
  have hj_lt := axisIndex_lt hM hq hx
  unfold axisIndex at hj_lt ⊢
  dsimp only at hj_lt ⊢
  set q := L / M
  set r := L % M
  split_ifs with h
  · set j := x / (q + 1)
    have hjr : j < r := Nat.div_lt_of_lt_mul (by linarith)
    have h1 : axisStart L M j = j * (q + 1) := by
      unfold axisStart; rw [min_eq_left hjr.le]; ring
    have h2 : axisStart L M (j + 1) = (j + 1) * (q + 1) := by
      unfold axisStart; rw [min_eq_left hjr]; ring
    rw [h1, h2]
    have hmod : (q + 1) * j + x % (q + 1) = x := Nat.div_add_mod x (q + 1)
    have hmlt : x % (q + 1) < q + 1 := Nat.mod_lt x (Nat.succ_pos q)
    have hcm : j * (q + 1) = (q + 1) * j := mul_comm _ _
    have hcm1 : (j + 1) * (q + 1) = (q + 1) * j + (q + 1) := by ring
    constructor <;> omega
  · set j := (x - r * (q + 1)) / q
    have h1 : axisStart L M (r + j) = r * (q + 1) + j * q := by
      unfold axisStart; rw [min_eq_right (Nat.le_add_right r j)]; ring
    have h2 : axisStart L M (r + j + 1) = r * (q + 1) + (j + 1) * q := by
      unfold axisStart
      rw [min_eq_right (Nat.le_trans (Nat.le_add_right r j) (Nat.le_succ _))]; ring
    rw [h1, h2]
    have hmod : q * j + (x - r * (q + 1)) % q = x - r * (q + 1) :=
      Nat.div_add_mod (x - r * (q + 1)) q
    have hmlt : (x - r * (q + 1)) % q < q := Nat.mod_lt (x - r * (q + 1)) hq
    have hge : r * (q + 1) ≤ x := le_of_not_gt h
    have hcm : j * q = q * j := mul_comm _ _
    have hcm1 : (j + 1) * q = q * j + q := by ring
    constructor <;> omega

theorem axisIndex_unique {L M x j : ℕ} (hM : 0 < M) (hq : 0 < L / M) (hx : x < L)
    (h1 : axisStart L M j ≤ x) (h2 : x < axisStart L M (j + 1)) :
    axisIndex L M x = j := by
  have hspec := axisIndex_spec hM hq hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := axisStart_mono (L := L) (M := M) (show axisIndex L M x + 1 ≤ j by omega)
    omega
  · have := axisStart_mono (L := L) (M := M) (show j + 1 ≤ axisIndex L M x by omega)
    omega

/-- When `N = ⌊L / (20 d K)⌋ ≥ 1`, the cell width `q = L / (N K)` satisfies `20 d ≤ q < 40 d`,
so every balanced cell interval has length `q` or `q + 1 ∈ [20 d, 40 d]`! -/
theorem cell_width_bounds {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    20 * d ≤ L / (N_of_Ld L d * K_of_d d) ∧
    L / (N_of_Ld L d * K_of_d d) + 1 ≤ 40 * d := by
  set K := K_of_d d
  set N := N_of_Ld L d
  have hK : 1 ≤ K := K_of_d_pos hd
  have hNK : 0 < N * K := Nat.mul_pos hN hK
  have hstep : 0 < 20 * d * K := by positivity
  have hlo : N * (20 * d * K) ≤ L := Nat.div_mul_le_self L (20 * d * K)
  have hhi : L < (N + 1) * (20 * d * K) := by
    have hmod : 20 * d * K * N + L % (20 * d * K) = L := Nat.div_add_mod L (20 * d * K)
    have hlt := Nat.mod_lt L hstep
    nlinarith
  have hq_lo : 20 * d ≤ L / (N * K) := by
    rw [Nat.le_div_iff_mul_le hNK]
    nlinarith
  have hq_hi : L / (N * K) < 40 * d := by
    rw [Nat.div_lt_iff_lt_mul hNK]
    have hN2 : N + 1 ≤ 2 * N := by omega
    have h1 : (N + 1) * (20 * d * K) ≤ (2 * N) * (20 * d * K) :=
      Nat.mul_le_mul_right _ hN2
    nlinarith
  exact ⟨hq_lo, by omega⟩

/-! ## 2. Concrete Cell and Block Maps on `Site L` & Light-Cone Bridge -/

/-- Coarse cell coordinate `(c_r, c_c) ∈ grid (N * K)` of physical site `x : Site L`. -/
def cellOf (L d : ℕ) (x : Site L) : Point :=
  let M := N_of_Ld L d * K_of_d d
  (axisIndex L M x.1.1, axisIndex L M x.2.1)

/-- Coarse block coordinate `(b_r, b_c) ∈ grid N` of physical site `x : Site L`. -/
def blockOf (L d : ℕ) (x : Site L) : Point :=
  let c := cellOf L d x
  (c.1 / K_of_d d, c.2 / K_of_d d)

/-- Block containing cell `u : Point`. -/
def cellBlock (d : ℕ) (u : Point) : Point :=
  (u.1 / K_of_d d, u.2 / K_of_d d)

/-- Physical sites belonging to coarse cell `u`. -/
def cellSites (L d : ℕ) (u : Point) : Finset (Site L) :=
  univ.filter fun x => cellOf L d x = u

/-- Physical sites belonging to coarse block `v`. -/
def blockSites (L d : ℕ) (v : Point) : Finset (Site L) :=
  univ.filter fun x => blockOf L d x = v

theorem cellOf_in_grid {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (x : Site L) :
    cellOf L d x ∈ grid (N_of_Ld L d * K_of_d d) := by
  have hK := K_of_d_pos hd
  have hM : 0 < N_of_Ld L d * K_of_d d := Nat.mul_pos hN hK
  have hq : 0 < L / (N_of_Ld L d * K_of_d d) := by
    have := (cell_width_bounds hd hN).1; omega
  exact grid_mem.mpr ⟨axisIndex_lt hM hq x.1.2, axisIndex_lt hM hq x.2.2⟩

theorem blockOf_in_grid {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (x : Site L) :
    blockOf L d x ∈ grid (N_of_Ld L d) := by
  have hK : 0 < K_of_d d := K_of_d_pos hd
  have hc := grid_mem.mp (cellOf_in_grid hd hN x)
  exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.div_lt_of_lt_mul (by linarith)⟩

theorem blockOf_eq_cellBlock (L d : ℕ) (x : Site L) :
    blockOf L d x = cellBlock d (cellOf L d x) := rfl

/-- Exact site-count bound per coarse cell: `(20 d)^2 ≤ |cellSites L d u| ≤ (40 d)^2`. -/
theorem cellSites_card_bounds {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {u : Point} (hu : u ∈ grid (N_of_Ld L d * K_of_d d)) :
    (20 * d) ^ 2 ≤ (cellSites L d u).card ∧ (cellSites L d u).card ≤ (40 * d) ^ 2 := by
  set M := N_of_Ld L d * K_of_d d
  have hK := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hq : 0 < L / M := by omega
  have hu' := grid_mem.mp hu
  let I1 := Ico (axisStart L M u.1) (axisStart L M (u.1 + 1))
  let I2 := Ico (axisStart L M u.2) (axisStart L M (u.2 + 1))
  have hcard : (cellSites L d u).card = (I1 ×ˢ I2).card := by
    refine Finset.card_bij (fun x _ => (x.1.1, x.2.1)) ?_ ?_ ?_
    · intro x hx
      have heq := (mem_filter.mp hx).2
      have h1 := axisIndex_spec hM hq x.1.2
      have h2 := axisIndex_spec hM hq x.2.2
      have he1 : axisIndex L M x.1.1 = u.1 := congrArg Prod.fst heq
      have he2 : axisIndex L M x.2.1 = u.2 := congrArg Prod.snd heq
      rw [he1] at h1; rw [he2] at h2
      exact mem_product.mpr ⟨mem_Ico.mpr h1, mem_Ico.mpr h2⟩
    · intro x₁ _ x₂ _ heq
      exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
    · intro p hp
      have ⟨hp1, hp2⟩ := mem_product.mp hp
      have hp1' := mem_Ico.mp hp1; have hp2' := mem_Ico.mp hp2
      have hL1 : p.1 < L := lt_of_lt_of_le hp1'.2
        ((axisStart_mono (show u.1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM))
      have hL2 : p.2 < L := lt_of_lt_of_le hp2'.2
        ((axisStart_mono (show u.2 + 1 ≤ M by omega)).trans_eq (axisStart_end hM))
      refine ⟨(⟨p.1, hL1⟩, ⟨p.2, hL2⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact Prod.ext (axisIndex_unique hM hq hL1 hp1'.1 hp1'.2)
        (axisIndex_unique hM hq hL2 hp2'.1 hp2'.2)
  rw [hcard, card_product, Nat.card_Ico, Nat.card_Ico]
  have hlen1_lo : 20 * d ≤ axisStart L M (u.1 + 1) - axisStart L M u.1 := by
    rw [axisStart_step, Nat.add_sub_cancel_left]; omega
  have hlen1_hi : axisStart L M (u.1 + 1) - axisStart L M u.1 ≤ 40 * d := by
    rw [axisStart_step, Nat.add_sub_cancel_left]; split_ifs <;> omega
  have hlen2_lo : 20 * d ≤ axisStart L M (u.2 + 1) - axisStart L M u.2 := by
    rw [axisStart_step, Nat.add_sub_cancel_left]; omega
  have hlen2_hi : axisStart L M (u.2 + 1) - axisStart L M u.2 ≤ 40 * d := by
    rw [axisStart_step, Nat.add_sub_cancel_left]; split_ifs <;> omega
  constructor
  · rw [sq]; exact Nat.mul_le_mul hlen1_lo hlen2_lo
  · rw [sq]; exact Nat.mul_le_mul hlen1_hi hlen2_hi

/-- Exact site-count bound per coarse block: `|blockSites L d v| ≤ M_d = (40 d K)^2` and `> 0`. -/
theorem blockSites_card_bounds {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {v : Point} (hv : v ∈ grid (N_of_Ld L d)) :
    (20 * d * K_of_d d) ^ 2 ≤ (blockSites L d v).card ∧
    (blockSites L d v).card ≤ blockCap d := by
  set K := K_of_d d
  set N := N_of_Ld L d
  set M := N * K
  have hK := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hv' := grid_mem.mp hv
  let C := Ico (v.1 * K) ((v.1 + 1) * K) ×ˢ Ico (v.2 * K) ((v.2 + 1) * K)
  have hC_sub : C ⊆ grid M := by
    intro u hu
    have ⟨h1, h2⟩ := mem_product.mp hu
    have h1' := mem_Ico.mp h1; have h2' := mem_Ico.mp h2
    have hm1 : (v.1 + 1) * K ≤ M := Nat.mul_le_mul_right K (by omega)
    have hm2 : (v.2 + 1) * K ≤ M := Nat.mul_le_mul_right K (by omega)
    exact grid_mem.mpr ⟨lt_of_lt_of_le h1'.2 hm1, lt_of_lt_of_le h2'.2 hm2⟩
  have hC_card : C.card = K * K := by
    simp only [C, card_product, Nat.card_Ico]
    have h1 : (v.1 + 1) * K - v.1 * K = K := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    have h2 : (v.2 + 1) * K - v.2 * K = K := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [h1, h2]
  have hbiU : blockSites L d v = C.biUnion (cellSites L d) := by
    ext x
    simp only [blockSites, cellSites, mem_filter, mem_univ, true_and, mem_biUnion, C,
      mem_product, mem_Ico]
    constructor
    · intro hb
      refine ⟨cellOf L d x, ⟨?_, ?_⟩, rfl⟩
      · have h1 : (cellOf L d x).1 / K = v.1 := congrArg Prod.fst hb
        have hmod : K * v.1 + (cellOf L d x).1 % K = (cellOf L d x).1 := by
          rw [← h1]; exact Nat.div_add_mod (cellOf L d x).1 K
        have hlt : (cellOf L d x).1 % K < K := Nat.mod_lt (cellOf L d x).1 hK
        have hcm : v.1 * K = K * v.1 := mul_comm _ _
        have hcm1 : (v.1 + 1) * K = K * v.1 + K := by ring
        constructor <;> omega
      · have h2 : (cellOf L d x).2 / K = v.2 := congrArg Prod.snd hb
        have hmod : K * v.2 + (cellOf L d x).2 % K = (cellOf L d x).2 := by
          rw [← h2]; exact Nat.div_add_mod (cellOf L d x).2 K
        have hlt : (cellOf L d x).2 % K < K := Nat.mod_lt (cellOf L d x).2 hK
        have hcm : v.2 * K = K * v.2 := mul_comm _ _
        have hcm1 : (v.2 + 1) * K = K * v.2 + K := by ring
        constructor <;> omega
    · rintro ⟨u, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hu⟩
      have hd1 : u.1 / K = v.1 := by
        have hlo : v.1 ≤ u.1 / K := (Nat.le_div_iff_mul_le hK).mpr h1a
        have hhi : u.1 / K < v.1 + 1 := (Nat.div_lt_iff_lt_mul hK).mpr h1b
        omega
      have hd2 : u.2 / K = v.2 := by
        have hlo : v.2 ≤ u.2 / K := (Nat.le_div_iff_mul_le hK).mpr h2a
        have hhi : u.2 / K < v.2 + 1 := (Nat.div_lt_iff_lt_mul hK).mpr h2b
        omega
      unfold blockOf; rw [hu]; exact Prod.ext hd1 hd2
  have hpw : (C : Set Point).PairwiseDisjoint (cellSites L d) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (cellSites L d u₁) (cellSites L d u₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  rw [hbiU, Finset.card_biUnion hpw]
  have hlo_sum : ∑ u ∈ C, (20 * d) ^ 2 ≤ ∑ u ∈ C, (cellSites L d u).card :=
    sum_le_sum fun u hu => (cellSites_card_bounds hd hN (hC_sub hu)).1
  have hhi_sum : ∑ u ∈ C, (cellSites L d u).card ≤ ∑ u ∈ C, (40 * d) ^ 2 :=
    sum_le_sum fun u hu => (cellSites_card_bounds hd hN (hC_sub hu)).2
  rw [sum_const, hC_card, smul_eq_mul] at hlo_sum hhi_sum
  unfold blockCap
  constructor
  · calc (20 * d * K) ^ 2 = K * K * (20 * d) ^ 2 := by ring
      _ ≤ _ := hlo_sum
  · calc _ ≤ K * K * (40 * d) ^ 2 := hhi_sum
      _ = (40 * d * K) ^ 2 := by ring

/-- Exact 1D physical distance separation from index gap `a + g ≤ b` (for `g ≥ 2`). -/
theorem axis_gap_physical_dist {L M x y : ℕ} (hM : 0 < M) (hq : 0 < L / M)
    (hx : x < L) (hy : y < L) {g : ℕ} (hg : 2 ≤ g)
    (hsep : axisIndex L M x + g ≤ axisIndex L M y) :
    (g - 1) * (L / M) < y - x ∧ x < y := by
  have hx' := axisIndex_spec hM hq hx
  have hy' := axisIndex_spec hM hq hy
  have hab : axisIndex L M x + 1 ≤ axisIndex L M y := by omega
  have hgap := axisStart_gap_ge (L := L) (M := M) hab
  have hsub : axisIndex L M y - (axisIndex L M x + 1) ≥ g - 1 := by omega
  have hmul : (g - 1) * (L / M) ≤ (axisIndex L M y - (axisIndex L M x + 1)) * (L / M) :=
    Nat.mul_le_mul_right _ hsub
  have hmono := axisStart_mono (L := L) (M := M) hab
  constructor <;> omega

/-- **Key Bridge Lemma:** Non-touching blocks are separated by physical graph distance `> 2 d`
(in fact `> 20 d K ≥ 20 d`)! -/
theorem non_touch_blocks_dist_gt_2d {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {x y : Site L} (hnt : ¬ touch (blockOf L d x) (blockOf L d y)) :
    2 * d < gridDist x y := by
  set K := K_of_d d
  set M := N_of_Ld L d * K
  have hK : 1 ≤ K := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hq_lo : 20 * d ≤ L / M := (cell_width_bounds hd hN).1
  have hq : 0 < L / M := by omega
  have hdiv_sep : ∀ a b : ℕ, a / K + 2 ≤ b / K → a + (K + 1) ≤ b := by
    intro a b hab
    have ha := Nat.div_add_mod a K
    have hb := Nat.div_add_mod b K
    have hma := Nat.mod_lt a hK
    have hmb := Nat.mod_lt b hK
    have hmul : K * (a / K + 2) ≤ K * (b / K) := Nat.mul_le_mul_left K hab
    have hexp : K * (a / K + 2) = K * (a / K) + 2 * K := by ring
    omega
  have hor : (blockOf L d x).1 + 2 ≤ (blockOf L d y).1 ∨
      (blockOf L d y).1 + 2 ≤ (blockOf L d x).1 ∨
      (blockOf L d x).2 + 2 ≤ (blockOf L d y).2 ∨
      (blockOf L d y).2 + 2 ≤ (blockOf L d x).2 := by
    unfold touch at hnt; omega
  unfold gridDist
  rcases hor with h | h | h | h
  · have hc := hdiv_sep _ _ h
    have ⟨hd1, _⟩ := axis_gap_physical_dist hM hq x.1.2 y.1.2 (by omega) hc
    rw [Nat.add_sub_cancel] at hd1
    have : 2 * d < K * (L / M) := by nlinarith
    have : x.1.1 ≤ y.1.1 := by omega
    rw [← natDist_eq_intNatAbs, natDist_eq_sub_of_le this]; omega
  · have hc := hdiv_sep _ _ h
    have ⟨hd1, _⟩ := axis_gap_physical_dist hM hq y.1.2 x.1.2 (by omega) hc
    rw [Nat.add_sub_cancel] at hd1
    have : 2 * d < K * (L / M) := by nlinarith
    have : y.1.1 ≤ x.1.1 := by omega
    rw [← natDist_eq_intNatAbs, natDist_comm, natDist_eq_sub_of_le this]; omega
  · have hc := hdiv_sep _ _ h
    have ⟨hd1, _⟩ := axis_gap_physical_dist hM hq x.2.2 y.2.2 (by omega) hc
    rw [Nat.add_sub_cancel] at hd1
    have : 2 * d < K * (L / M) := by nlinarith
    have : x.2.1 ≤ y.2.1 := by omega
    rw [← natDist_eq_intNatAbs (x.2.1) (y.2.1), natDist_eq_sub_of_le this]; omega
  · have hc := hdiv_sep _ _ h
    have ⟨hd1, _⟩ := axis_gap_physical_dist hM hq y.2.2 x.2.2 (by omega) hc
    rw [Nat.add_sub_cancel] at hd1
    have : 2 * d < K * (L / M) := by nlinarith
    have : y.2.1 ≤ x.2.1 := by omega
    rw [← natDist_eq_intNatAbs (x.2.1) (y.2.1), natDist_comm, natDist_eq_sub_of_le this]; omega

/-- **Concrete `FinalLayer.LocalMoments` on the actual depth-`d` 2D circuit** with respect
to the concrete coarse block map `blockOf L d`! -/
theorem circuit_block_localMoments {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    LocalMoments (blockOf L d) (walsh (circuitBorn L d U)) :=
  circuit_localMoments L d U (blockOf L d) (fun _ _ => non_touch_blocks_dist_gt_2d hd hN)

/-- **5-Separated Block Neighborhoods:** Any two sites in closed 8-neighborhoods of
distinct 5-separated blocks have physical graph distance `> 2 d`! -/
theorem separated_5_blocks_dist_gt_2d {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {v₁ v₂ : Point} (hsep : v₁.1 + 5 ≤ v₂.1 ∨ v₂.1 + 5 ≤ v₁.1 ∨ v₁.2 + 5 ≤ v₂.2 ∨ v₂.2 + 5 ≤ v₁.2)
    {x y : Site L} (hx : touch (blockOf L d x) v₁) (hy : touch (blockOf L d y) v₂) :
    2 * d < gridDist x y := by
  apply non_touch_blocks_dist_gt_2d hd hN
  unfold touch at hx hy ⊢
  omega

/-- **Row-to-Block Distance Conversion (SM line 401):**
If physical rows of `x` and `y` differ by at least `w + 1`, then their blocks satisfy
`spanAtLeast (blockOf L d x) (blockOf L d y) R` with `R = natDist (blockOf L d x).1 (blockOf L d y).1`
and `(w : ℝ) / (40 * d * K_of_d d) - 1 ≤ R`! -/
theorem row_dist_to_block_dist {L d w : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {x y : Site L} (hrow : w + 1 ≤ natDist x.1.1 y.1.1) :
    let R := natDist (blockOf L d x).1 (blockOf L d y).1
    spanAtLeast (blockOf L d x) (blockOf L d y) R ∧
    (w : ℝ) / (40 * (d : ℝ) * (K_of_d d : ℝ)) - 1 ≤ (R : ℝ) := by
  set K := K_of_d d
  set M := N_of_Ld L d * K
  have hK : 1 ≤ K := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hq : 0 < L / M := by omega
  let R := natDist (blockOf L d x).1 (blockOf L d y).1
  refine ⟨?_, ?_⟩
  · refine ⟨true, ?_⟩
    simp only [coord, ↓reduceIte, R]
    rcases le_total (blockOf L d x).1 (blockOf L d y).1 with h | h
    · left; rw [natDist_eq_sub_of_le h]; omega
    · right; rw [natDist_comm, natDist_eq_sub_of_le h]; omega
  · -- Upper bound `natDist x.1.1 y.1.1` in terms of `R`:
    have hupper : natDist x.1.1 y.1.1 ≤ (R + 1) * (40 * d * K) := by
      have hdir : ∀ a b : Site L, a.1.1 ≤ b.1.1 →
          b.1.1 - a.1.1 ≤ (natDist (blockOf L d a).1 (blockOf L d b).1 + 1) * (40 * d * K) := by
        intro a b hab
        have ha := axisIndex_spec hM hq a.1.2
        have hb := axisIndex_spec hM hq b.1.2
        have hc_le : axisIndex L M a.1.1 ≤ axisIndex L M b.1.1 := by
          by_contra hlt
          have := axisStart_mono (L := L) (M := M) (show axisIndex L M b.1.1 + 1 ≤ axisIndex L M a.1.1 by omega)
          omega
        have hbl_le : (blockOf L d a).1 ≤ (blockOf L d b).1 := Nat.div_le_div_right hc_le
        have hcell_diff : axisIndex L M b.1.1 + 1 - axisIndex L M a.1.1 ≤
            ((blockOf L d b).1 - (blockOf L d a).1 + 1) * K := by
          have ha1 := Nat.div_add_mod (axisIndex L M a.1.1) K
          have hb1 := Nat.div_add_mod (axisIndex L M b.1.1) K
          have hmb := Nat.mod_lt (axisIndex L M b.1.1) hK
          change K * (blockOf L d a).1 + _ = _ at ha1
          change K * (blockOf L d b).1 + _ = _ at hb1
          have hsub_mul : ((blockOf L d b).1 - (blockOf L d a).1) * K + (blockOf L d a).1 * K =
              (blockOf L d b).1 * K := by rw [← Nat.add_mul, Nat.sub_add_cancel hbl_le]
          have hcm1 : K * (blockOf L d a).1 = (blockOf L d a).1 * K := mul_comm _ _
          have hcm2 : K * (blockOf L d b).1 = (blockOf L d b).1 * K := mul_comm _ _
          have hcm3 : ((blockOf L d b).1 - (blockOf L d a).1 + 1) * K =
              ((blockOf L d b).1 - (blockOf L d a).1) * K + K := by ring
          omega
        have hgap := axisStart_gap_le (L := L) (M := M) (show axisIndex L M a.1.1 ≤ axisIndex L M b.1.1 + 1 by omega)
        have hba : b.1.1 - a.1.1 ≤ axisStart L M (axisIndex L M b.1.1 + 1) - axisStart L M (axisIndex L M a.1.1) := by
          omega
        have hstep1 : (axisIndex L M b.1.1 + 1 - axisIndex L M a.1.1) * (L / M + 1) ≤
            (((blockOf L d b).1 - (blockOf L d a).1 + 1) * K) * (40 * d) :=
          Nat.mul_le_mul hcell_diff hwb.2
        have hR_eq : natDist (blockOf L d a).1 (blockOf L d b).1 = (blockOf L d b).1 - (blockOf L d a).1 :=
          natDist_eq_sub_of_le hbl_le
        rw [hR_eq]
        calc b.1.1 - a.1.1
            ≤ (axisIndex L M b.1.1 + 1 - axisIndex L M a.1.1) * (L / M + 1) := hba.trans hgap
          _ ≤ (((blockOf L d b).1 - (blockOf L d a).1 + 1) * K) * (40 * d) := hstep1
          _ = ((blockOf L d b).1 - (blockOf L d a).1 + 1) * (40 * d * K) := by ring
      rcases le_total x.1.1 y.1.1 with h | h
      · rw [natDist_eq_sub_of_le h]; exact hdir x y h
      · rw [natDist_comm, natDist_eq_sub_of_le h]
        have := hdir y x h; rwa [natDist_comm] at this
    have hnat : w ≤ (R + 1) * (40 * d * K) := by omega
    have hreal : (w : ℝ) ≤ ((R : ℝ) + 1) * (40 * (d : ℝ) * (K : ℝ)) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < 40 * (d : ℝ) * (K : ℝ) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    exact hreal

/-! ## 3. Concrete SM Eq. (S23) Defect Indicator and `BlockLayout` -/

/-- Set of occupied cells for a subset `S` of physical sites. -/
def occCells (L d : ℕ) (S : Finset (Site L)) : Finset Point :=
  S.image (cellOf L d)

/-- Number of occupied cells of `S` inside block `v`. -/
def blockOccCount (L d : ℕ) (S : Finset (Site L)) (v : Point) : ℕ :=
  ((occCells L d S).filter fun u => cellBlock d u = v).card

/-- Dense block predicate: `k(v) ≥ τ K^2` with `τ = 1/100` (exact integer form `K^2 ≤ 100 k`). -/
def isDenseCount (K k : ℕ) : Prop := K ^ 2 ≤ 100 * k

instance (K k : ℕ) : Decidable (isDenseCount K k) := inferInstanceAs (Decidable (K ^ 2 ≤ 100 * k))

/-- Concrete SM Eq. (S23) defect block set `B(S) ⊆ grid N`:
`v ∈ B(S)` iff `N_v` contains both a dense and a sparse block, or `v` is sparse and occupied. -/
def defectBlocks (L d : ℕ) (S : Finset (Site L)) : Labels :=
  let N := N_of_Ld L d
  let K := K_of_d d
  (grid N).filter fun v =>
    ((∃ u ∈ grid N, touch v u ∧ isDenseCount K (blockOccCount L d S u)) ∧
     (∃ u ∈ grid N, touch v u ∧ ¬ isDenseCount K (blockOccCount L d S u))) ∨
    (¬ isDenseCount K (blockOccCount L d S v) ∧ 0 < blockOccCount L d S v)

theorem defectBlocks_sub_grid (L d : ℕ) (S : Finset (Site L)) :
    defectBlocks L d S ⊆ grid (N_of_Ld L d) := filter_subset _ _

theorem blockOccCount_pos_iff {L d : ℕ} (S : Finset (Site L)) (v : Point) :
    0 < blockOccCount L d S v ↔ v ∈ S.image (blockOf L d) := by
  unfold blockOccCount occCells
  rw [Finset.card_pos]
  constructor
  · rintro ⟨u, hu⟩
    have ⟨hu_img, hub⟩ := mem_filter.mp hu
    rcases mem_image.mp hu_img with ⟨x, hx, rfl⟩
    exact mem_image.mpr ⟨x, hx, hub⟩
  · rintro hv
    rcases mem_image.mp hv with ⟨x, hx, rfl⟩
    exact ⟨cellOf L d x, mem_filter.mpr ⟨mem_image_of_mem _ hx, rfl⟩⟩

/-- **Exact Proof of `markedBoundary` for Concrete `defectBlocks` (SM Sec. IV.A):** -/
theorem defectBlocks_markedBoundary {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (S : Finset (Site L)) :
    markedBoundary (grid (N_of_Ld L d)) (S.image (blockOf L d)) (defectBlocks L d S) := by
  intro x hx y hy hxy
  have hx_grid : x ∈ grid (N_of_Ld L d) := by
    rcases mem_image.mp hx with ⟨s, _, rfl⟩
    exact blockOf_in_grid hd hN s
  have ⟨hy_grid, hy_not⟩ := mem_sdiff.mp hy
  have hx_pos : 0 < blockOccCount L d S x := (blockOccCount_pos_iff S x).mpr hx
  have hy_zero : blockOccCount L d S y = 0 := by
    by_contra hnz
    exact hy_not ((blockOccCount_pos_iff S y).mp (Nat.pos_of_ne_zero hnz))
  have hK : 1 ≤ K_of_d d := K_of_d_pos hd
  have hy_sparse : ¬ isDenseCount (K_of_d d) (blockOccCount L d S y) := by
    rw [hy_zero]; unfold isDenseCount; nlinarith
  refine mem_filter.mpr ⟨hx_grid, ?_⟩
  by_cases hxd : isDenseCount (K_of_d d) (blockOccCount L d S x)
  · left
    exact ⟨⟨x, hx_grid, ⟨by omega, by omega, by omega, by omega⟩, hxd⟩,
      ⟨y, hy_grid, hxy.1, hy_sparse⟩⟩
  · right
    exact ⟨hxd, hx_pos⟩

/-- Concrete `FinalLayer.BlockLayout` for any subset `Λ ⊆ Site L`, distinct endpoints `i, j ∈ Λ`,
and unread blocks `P ⊆ grid N` in distinct rows disjoint from `Λ`! -/
def concreteBlockLayout {L d R : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (Λ : Finset (Site L)) (P : Labels) (i j : ↥Λ)
    (hP_grid : P ⊆ grid (N_of_Ld L d))
    (hP_unread : ∀ x : ↥Λ, blockOf L d x.1 ∉ P)
    (hP_rows : Set.InjOn Prod.fst (↑P : Set Point))
    (hdist : spanAtLeast (blockOf L d i.1) (blockOf L d j.1) R) :
    BlockLayout (fun x : ↥Λ => blockOf L d x.1) (N_of_Ld L d) R P
      (fun S : Finset ↥Λ => defectBlocks L d (S.image Subtype.val)) i j where
  inside x := blockOf_in_grid hd hN x.1
  holes := hP_grid
  unread := hP_unread
  distinct := hP_rows
  distance := hdist
  marked S := by
    have himg : S.image (fun x : ↥Λ => blockOf L d x.1) =
        (S.image Subtype.val).image (blockOf L d) := by
      ext v; simp
    rw [himg]
    exact defectBlocks_markedBoundary hd hN (S.image Subtype.val)

/-! ## 4. Concrete SM Section III.A Rectangle Selection (Mixed & Sparse Regimes) -/

/-- Cells belonging to block `v` (in `grid (N * K)`). -/
def blockCells (K : ℕ) (v : Point) : Finset Point :=
  Ico (v.1 * K) ((v.1 + 1) * K) ×ˢ Ico (v.2 * K) ((v.2 + 1) * K)

/-- Cells in the closed 8-neighborhood `N_v` of block `v` (clipped to `grid (N * K)`). -/
def nhbdCells (N K : ℕ) (v : Point) : Finset Point :=
  ((grid N).filter (touch v)).biUnion (blockCells K)

theorem blockCells_card (K : ℕ) (v : Point) : (blockCells K v).card = K ^ 2 := by
  simp only [blockCells, card_product, Nat.card_Ico, sq]
  have h1 : (v.1 + 1) * K - v.1 * K = K := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have h2 : (v.2 + 1) * K - v.2 * K = K := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [h1, h2]

theorem nhbdCells_card_le (N K : ℕ) (v : Point) : (nhbdCells N K v).card ≤ 9 * K ^ 2 := by
  have hsub : (grid N).filter (touch v) ⊆ patch v := fun u hu =>
    patch_mem.mpr (mem_filter.mp hu).2
  have hpc : (patch v).card ≤ 9 := by
    rw [patch, card_product, Nat.card_Icc, Nat.card_Icc]
    exact Nat.mul_le_mul (show v.1 + 1 + 1 - (v.1 - 1) ≤ 3 by omega)
      (show v.2 + 1 + 1 - (v.2 - 1) ≤ 3 by omega)
  calc (nhbdCells N K v).card
      ≤ ∑ u ∈ (grid N).filter (touch v), (blockCells K u).card := card_biUnion_le
    _ = ((grid N).filter (touch v)).card * K ^ 2 := by
        simp_rw [blockCells_card, sum_const, smul_eq_mul]
    _ ≤ 9 * K ^ 2 := Nat.mul_le_mul_right _ ((card_le_card hsub).trans hpc)

/-- Cells of a cell rectangle `V ⊆ grid M` touching an artificial side
(i.e. having a `strictSide` neighbor in `grid M \ V`). -/
def artificialCells (M : ℕ) (V : Finset Point) : Finset Point :=
  V.filter fun u => ∃ w ∈ grid M \ V, strictSide u w

/-- A cell rectangle `Icc r0 r1 ×ˢ Icc c0 c1` has at most `2 * ((r1 - r0 + 1) + (c1 - c0 + 1))`
boundary cells, and hence at most that many artificial-side cells. -/
theorem rect_artificialCells_le (M r0 r1 c0 c1 : ℕ) (hr : r0 ≤ r1) (hc : c0 ≤ c1) :
    let V := Icc r0 r1 ×ˢ Icc c0 c1
    (artificialCells M V).card ≤ 2 * (r1 - r0 + 1) + 2 * (c1 - c0 + 1) := by
  intro V
  let S1 := ({r0} ×ˢ Icc c0 c1) ∪ ({r1} ×ˢ Icc c0 c1)
  let S2 := (Icc r0 r1 ×ˢ {c0}) ∪ (Icc r0 r1 ×ˢ {c1})
  have hsub : artificialCells M V ⊆ S1 ∪ S2 := by
    intro u hu
    have ⟨huV, w, hw, hside⟩ := mem_filter.mp hu
    have hw_notV : w ∉ V := (mem_sdiff.mp hw).2
    have hu' := mem_product.mp huV
    have hu1 := mem_Icc.mp hu'.1; have hu2 := mem_Icc.mp hu'.2
    rw [strictSide_iff] at hside
    have hnot : ¬ (r0 ≤ w.1 ∧ w.1 ≤ r1 ∧ c0 ≤ w.2 ∧ w.2 ≤ c1) := by
      intro h; exact hw_notV (mem_product.mpr ⟨mem_Icc.mpr ⟨h.1, h.2.1⟩, mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩)
    simp only [S1, S2, mem_union, mem_product, mem_singleton, mem_Icc]
    rcases hside with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · left; right; exact ⟨by omega, hu2⟩
    · left; left; exact ⟨by omega, hu2⟩
    · right; right; exact ⟨hu1, by omega⟩
    · right; left; exact ⟨hu1, by omega⟩
  have h1 : S1.card ≤ 2 * (c1 - c0 + 1) := by
    calc S1.card ≤ ({r0} ×ˢ Icc c0 c1).card + ({r1} ×ˢ Icc c0 c1).card := card_union_le _ _
      _ = 2 * (c1 - c0 + 1) := by simp [card_product, Nat.card_Icc]; omega
  have h2 : S2.card ≤ 2 * (r1 - r0 + 1) := by
    calc S2.card ≤ (Icc r0 r1 ×ˢ {c0}).card + (Icc r0 r1 ×ˢ {c1}).card := card_union_le _ _
      _ = 2 * (r1 - r0 + 1) := by simp [card_product, Nat.card_Icc]; omega
  calc (artificialCells M V).card ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le _ _
    _ ≤ 2 * (r1 - r0 + 1) + 2 * (c1 - c0 + 1) := by omega

/-- **SM Section III.A (Mixed Neighborhood Rectangle Selection):**
If `N_v` contains both a dense block and a sparse block (for `A₁ ∪ A₂`), there exists a
two-block rectangle `V = blockCells K u_d ∪ blockCells K u_s ⊆ N_v` (with `strictSide u_d u_s`)
and a copy `A ∈ {A₁, A₂}` such that:
- `K^2 ≤ 200 * k` (`k ≥ τ K^2 / 2`),
- `100 * k ≤ 101 * K^2` (`k ≤ (1 + τ) K^2`),
- `k ≤ 2 * (V \ (A ∩ V)).card` (at least `k / 2` empty cells),
- `b ≤ 6 * K` (cells of `A ∩ V` touching artificial sides of `V`)! -/
theorem select_mixed_rect {N K : ℕ} (hK : 1 ≤ K) {v : Point} (hv : v ∈ grid N)
    (A₁ A₂ : Finset Point)
    (hdense : ∃ u ∈ grid N, touch v u ∧ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u).card)
    (hsparse : ∃ u ∈ grid N, touch v u ∧ ¬ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u).card) :
    ∃ (r0 r1 c0 c1 : ℕ) (copy : Bool),
      r0 ≤ r1 ∧ c0 ≤ c1 ∧ r1 < N * K ∧ c1 < N * K ∧
      r1 - r0 + 1 ≤ 3 * K ∧ c1 - c0 + 1 ≤ 3 * K ∧
      (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells N K v ∧
      let V := Icc r0 r1 ×ˢ Icc c0 c1
      let A := if copy then A₂ else A₁
      let k := (A ∩ V).card
      let b := (A ∩ artificialCells (N * K) V).card
      K ^ 2 ≤ 200 * k ∧ 100 * k ≤ 101 * K ^ 2 ∧
      k ≤ 2 * (V \ (A ∩ V)).card ∧ b ≤ 6 * K := by
  let Nv : Finset Point := (grid N).filter (touch v)
  have hNv_rect : ∀ a ∈ Nv, ∀ b ∈ Nv, ∀ z : Point,
      a.1 ≤ z.1 → z.1 ≤ b.1 → a.2 ≤ z.2 → z.2 ≤ b.2 → z ∈ Nv := by
    intro a ha b hb z h1 h2 h3 h4
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    have hag := grid_mem.mp ha'.1; have hbg := grid_mem.mp hb'.1
    have hat := ha'.2; have hbt := hb'.2
    refine mem_filter.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold touch at hat hbt ⊢; omega
  -- `Nv` is a connected rectangle, so between any dense and sparse block in `Nv` there is a `strictSide` pair!
  have hNv_isl : island strictSide Nv := by
    let rmin := v.1 - 1; let rmax := min (v.1 + 1) (N - 1)
    let cmin := v.2 - 1; let cmax := min (v.2 + 1) (N - 1)
    have hv' := grid_mem.mp hv
    have hNv_eq : Nv = Icc rmin rmax ×ˢ Icc cmin cmax := by
      ext u
      simp only [Nv, mem_filter, grid_mem, touch, mem_product, mem_Icc, rmin, rmax, cmin, cmax,
        le_min_iff]
      omega
    rw [hNv_eq]
    exact box_island_strictSide (by dsimp only [rmin, rmax]; omega) (by dsimp only [cmin, cmax]; omega)
  obtain ⟨u_d0, hud0_g, hud0_t, hud0_d⟩ := hdense
  obtain ⟨u_s0, hus0_g, hus0_t, hus0_s⟩ := hsparse
  have hex_adj : ∃ u_d ∈ Nv, ∃ u_s ∈ Nv, strictSide u_d u_s ∧
      isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u_d).card ∧
      ¬ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u_s).card := by
    apply Classical.by_contradiction
    intro hno
    have hconst : ConstantOnEdges strictSide Nv (fun u => isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u).card) := by
      intro x hx y hy hxy
      constructor
      · intro hxd; exact Classical.by_contradiction fun hys => hno ⟨x, hx, y, hy, hxy, hxd, hys⟩
      · intro hyd; exact Classical.by_contradiction fun hxs => hno ⟨y, hy, x, hx, strictSide_symm hxy, hyd, hxs⟩
    have := hNv_isl.2 u_d0 (mem_filter.mpr ⟨hud0_g, hud0_t⟩) u_s0 (mem_filter.mpr ⟨hus0_g, hus0_t⟩) _ hconst
    exact hus0_s (this.mp hud0_d)
  obtain ⟨u_d, hud_Nv, u_s, hus_Nv, hadj, hud_d, hus_s⟩ := hex_adj
  have hud_g := grid_mem.mp (mem_filter.mp hud_Nv).1
  have hus_g := grid_mem.mp (mem_filter.mp hus_Nv).1
  -- The union `blockCells K u_d ∪ blockCells K u_s` is a rectangle of size `2 K × K` or `K × 2 K`!
  let r0 := min u_d.1 u_s.1 * K
  let r1 := (max u_d.1 u_s.1 + 1) * K - 1
  let c0 := min u_d.2 u_s.2 * K
  let c1 := (max u_d.2 u_s.2 + 1) * K - 1
  let V := Icc r0 r1 ×ˢ Icc c0 c1
  have hadj_iff := (strictSide_iff u_d u_s).mp hadj
  have hV_eq : V = blockCells K u_d ∪ blockCells K u_s := by
    ext p
    simp only [V, blockCells, mem_product, mem_Icc, mem_union, mem_Ico, r0, r1, c0, c1]
    rcases hadj_iff with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · have hmin1 : min u_d.1 u_s.1 = u_d.1 := min_eq_left (by omega)
      have hmax1 : max u_d.1 u_s.1 = u_s.1 := max_eq_right (by omega)
      rw [hmin1, hmax1, h2, min_self, max_self]
      have hmid : (u_d.1 + 1) * K = u_s.1 * K := by rw [h1]
      have hstep1 : u_d.1 * K + K = u_s.1 * K := by rw [← hmid]; ring
      have htop : (u_s.1 + 1) * K = u_s.1 * K + K := by ring
      have htop2 : (u_s.2 + 1) * K = u_s.2 * K + K := by ring
      constructor <;> omega
    · have hmin1 : min u_d.1 u_s.1 = u_s.1 := min_eq_right (by omega)
      have hmax1 : max u_d.1 u_s.1 = u_d.1 := max_eq_left (by omega)
      rw [hmin1, hmax1, h2, min_self, max_self]
      have hmid : (u_s.1 + 1) * K = u_d.1 * K := by rw [h1]
      have hstep1 : u_s.1 * K + K = u_d.1 * K := by rw [← hmid]; ring
      have htop : (u_d.1 + 1) * K = u_d.1 * K + K := by ring
      have htop2 : (u_s.2 + 1) * K = u_s.2 * K + K := by ring
      constructor <;> omega
    · have hmin2 : min u_d.2 u_s.2 = u_d.2 := min_eq_left (by omega)
      have hmax2 : max u_d.2 u_s.2 = u_s.2 := max_eq_right (by omega)
      rw [h1, min_self, max_self, hmin2, hmax2]
      have hmid : (u_d.2 + 1) * K = u_s.2 * K := by rw [h2]
      have hstep2 : u_d.2 * K + K = u_s.2 * K := by rw [← hmid]; ring
      have htop : (u_s.1 + 1) * K = u_s.1 * K + K := by ring
      have htop2 : (u_s.2 + 1) * K = u_s.2 * K + K := by ring
      constructor <;> omega
    · have hmin2 : min u_d.2 u_s.2 = u_s.2 := min_eq_right (by omega)
      have hmax2 : max u_d.2 u_s.2 = u_d.2 := max_eq_left (by omega)
      rw [h1, min_self, max_self, hmin2, hmax2]
      have hmid : (u_s.2 + 1) * K = u_d.2 * K := by rw [h2]
      have hstep2 : u_s.2 * K + K = u_d.2 * K := by rw [← hmid]; ring
      have htop : (u_s.1 + 1) * K = u_s.1 * K + K := by ring
      have htop2 : (u_d.2 + 1) * K = u_d.2 * K + K := by ring
      constructor <;> omega
  have hdisj_us : Disjoint (blockCells K u_d) (blockCells K u_s) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [blockCells, mem_product, mem_Ico] at hp1 hp2
    rcases hadj_iff with ⟨h1 | h1, _⟩ | ⟨_, h2 | h2⟩ <;> nlinarith
  have hV_card : V.card = 2 * K ^ 2 := by
    rw [hV_eq, card_union_of_disjoint hdisj_us, blockCells_card, blockCells_card]; ring
  have hV_sub : V ⊆ nhbdCells N K v := by
    rw [hV_eq]
    exact union_subset (subset_biUnion_of_mem _ hud_Nv) (subset_biUnion_of_mem _ hus_Nv)
  -- Pick the copy (`A₁` or `A₂`) with larger intersection with `blockCells K u_d`!
  let copy : Bool := decide ((A₁ ∩ blockCells K u_d).card < (A₂ ∩ blockCells K u_d).card)
  let A := if copy then A₂ else A₁
  have hA_dense : K ^ 2 ≤ 200 * (A ∩ blockCells K u_d).card := by
    have hunion : ((A₁ ∪ A₂) ∩ blockCells K u_d).card ≤
        (A₁ ∩ blockCells K u_d).card + (A₂ ∩ blockCells K u_d).card := by
      rw [Finset.union_inter_distrib_right]; exact card_union_le _ _
    unfold isDenseCount at hud_d
    by_cases hcmp : (A₁ ∩ blockCells K u_d).card < (A₂ ∩ blockCells K u_d).card
    · simp only [A, copy, hcmp, decide_true, ↓reduceIte]; omega
    · simp only [A, copy, hcmp, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hA_sparse : 100 * (A ∩ blockCells K u_s).card < K ^ 2 := by
    have hsubA : A ∩ blockCells K u_s ⊆ (A₁ ∪ A₂) ∩ blockCells K u_s := by
      apply inter_subset_inter_right
      dsimp only [A]; split_ifs <;> simp [subset_union_left, subset_union_right]
    have hle := card_le_card hsubA
    unfold isDenseCount at hus_s; omega
  have hA_split : (A ∩ V).card = (A ∩ blockCells K u_d).card + (A ∩ blockCells K u_s).card := by
    rw [hV_eq, Finset.inter_union_distrib_left,
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj_us)]
  have hA_dense_le : (A ∩ blockCells K u_d).card ≤ K ^ 2 :=
    (card_le_card inter_subset_right).trans (by rw [blockCells_card])
  have hk_lo : K ^ 2 ≤ 200 * (A ∩ V).card := by omega
  have hk_hi : 100 * (A ∩ V).card ≤ 101 * K ^ 2 := by omega
  have hempty : (A ∩ V).card ≤ 2 * (V \ (A ∩ V)).card := by
    rw [card_sdiff inter_subset_right, hV_card]; omega
  -- Perimeter bound: `r1 - r0 + 1 + (c1 - c0 + 1) = 3 K`, so `|artificialCells| ≤ 6 K`!
  have hdims : r0 ≤ r1 ∧ c0 ≤ c1 ∧ r1 < N * K ∧ c1 < N * K ∧
      r1 - r0 + 1 ≤ 3 * K ∧ c1 - c0 + 1 ≤ 3 * K ∧
      (r1 - r0 + 1) + (c1 - c0 + 1) = 3 * K := by
    have h1 : (max u_d.1 u_s.1 + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
    have h2 : (max u_d.2 u_s.2 + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
    have hKpos_mul : ∀ a : ℕ, 1 ≤ (a + 1) * K := fun a =>
      Nat.mul_pos (Nat.succ_pos a) hK
    have h1pos : 1 ≤ (max u_d.1 u_s.1 + 1) * K := hKpos_mul _
    have h2pos : 1 ≤ (max u_d.2 u_s.2 + 1) * K := hKpos_mul _
    have hstep_r : ∀ a : ℕ, (a + 1 + 1) * K = a * K + 2 * K := fun a => by ring
    have hstep_c : ∀ a : ℕ, (a + 1) * K = a * K + K := fun a => by ring
    rcases hadj_iff with ⟨h | h, he⟩ | ⟨he, h | h⟩
    · have hm1 : min u_d.1 u_s.1 = u_d.1 := min_eq_left (by omega)
      have hm2 : max u_d.1 u_s.1 = u_d.1 + 1 := by rw [← h]; exact max_eq_right (by omega)
      have hm3 : min u_d.2 u_s.2 = u_s.2 := by rw [he, min_self]
      have hm4 : max u_d.2 u_s.2 = u_s.2 := by rw [he, max_self]
      have hr_eq : r1 = u_d.1 * K + 2 * K - 1 := by dsimp only [r1]; rw [hm2, hstep_r]
      have hr0_eq : r0 = u_d.1 * K := by dsimp only [r0]; rw [hm1]
      have hc_eq : c1 = u_s.2 * K + K - 1 := by dsimp only [c1]; rw [hm4, hstep_c]
      have hc0_eq : c0 = u_s.2 * K := by dsimp only [c0]; rw [hm3]
      refine ⟨by omega, by omega, by dsimp only [r1]; omega, by dsimp only [c1]; omega,
        by omega, by omega, by omega⟩
    · have hm1 : min u_d.1 u_s.1 = u_s.1 := min_eq_right (by omega)
      have hm2 : max u_d.1 u_s.1 = u_s.1 + 1 := by rw [← h]; exact max_eq_left (by omega)
      have hm3 : min u_d.2 u_s.2 = u_s.2 := by rw [he, min_self]
      have hm4 : max u_d.2 u_s.2 = u_s.2 := by rw [he, max_self]
      have hr_eq : r1 = u_s.1 * K + 2 * K - 1 := by dsimp only [r1]; rw [hm2, hstep_r]
      have hr0_eq : r0 = u_s.1 * K := by dsimp only [r0]; rw [hm1]
      have hc_eq : c1 = u_s.2 * K + K - 1 := by dsimp only [c1]; rw [hm4, hstep_c]
      have hc0_eq : c0 = u_s.2 * K := by dsimp only [c0]; rw [hm3]
      refine ⟨by omega, by omega, by dsimp only [r1]; omega, by dsimp only [c1]; omega,
        by omega, by omega, by omega⟩
    · have hm1 : min u_d.1 u_s.1 = u_s.1 := by rw [he, min_self]
      have hm2 : max u_d.1 u_s.1 = u_s.1 := by rw [he, max_self]
      have hm3 : min u_d.2 u_s.2 = u_d.2 := min_eq_left (by omega)
      have hm4 : max u_d.2 u_s.2 = u_d.2 + 1 := by rw [← h]; exact max_eq_right (by omega)
      have hr_eq : r1 = u_s.1 * K + K - 1 := by dsimp only [r1]; rw [hm2, hstep_c]
      have hr0_eq : r0 = u_s.1 * K := by dsimp only [r0]; rw [hm1]
      have hc_eq : c1 = u_d.2 * K + 2 * K - 1 := by dsimp only [c1]; rw [hm4, hstep_r]
      have hc0_eq : c0 = u_d.2 * K := by dsimp only [c0]; rw [hm3]
      refine ⟨by omega, by omega, by dsimp only [r1]; omega, by dsimp only [c1]; omega,
        by omega, by omega, by omega⟩
    · have hm1 : min u_d.1 u_s.1 = u_s.1 := by rw [he, min_self]
      have hm2 : max u_d.1 u_s.1 = u_s.1 := by rw [he, max_self]
      have hm3 : min u_d.2 u_s.2 = u_s.2 := min_eq_right (by omega)
      have hm4 : max u_d.2 u_s.2 = u_s.2 + 1 := by rw [← h]; exact max_eq_left (by omega)
      have hr_eq : r1 = u_s.1 * K + K - 1 := by dsimp only [r1]; rw [hm2, hstep_c]
      have hr0_eq : r0 = u_s.1 * K := by dsimp only [r0]; rw [hm1]
      have hc_eq : c1 = u_s.2 * K + 2 * K - 1 := by dsimp only [c1]; rw [hm4, hstep_r]
      have hc0_eq : c0 = u_s.2 * K := by dsimp only [c0]; rw [hm3]
      refine ⟨by omega, by omega, by dsimp only [r1]; omega, by dsimp only [c1]; omega,
        by omega, by omega, by omega⟩
  have hb_le : (A ∩ artificialCells (N * K) V).card ≤ 6 * K := by
    have h1 : (A ∩ artificialCells (N * K) V).card ≤ (artificialCells (N * K) V).card :=
      card_le_card inter_subset_right
    have h2 : (artificialCells (N * K) V).card ≤ 2 * (r1 - r0 + 1) + 2 * (c1 - c0 + 1) :=
      rect_artificialCells_le (N * K) r0 r1 c0 c1 hdims.1 hdims.2.1
    omega
  exact ⟨r0, r1, c0, c1, copy, hdims.1, hdims.2.1, hdims.2.2.1, hdims.2.2.2.1,
    hdims.2.2.2.2.1, hdims.2.2.2.2.2.1, hV_sub, hk_lo, hk_hi, hempty, hb_le⟩

/-- **SM Section III.A (Sparse Neighborhood Clipped-Box Selection via `FinalLayer.shell_estimate`):**
If every block in `N_v` is sparse (for `A₁ ∪ A₂`) and `v` is occupied (contains an occupied cell `u`),
for `K ≥ 8` and `N ≥ 1`, there exists a clipped radius-`j` cell box `V_j ⊆ N_v` centered at `u`
and a copy `A ∈ {A₁, A₂}` such that:
- `1 ≤ k_j` and `100 * k_j ≤ 9 * K^2`,
- `k_j ≤ 2 * (V_j \ (A ∩ V_j)).card`,
- `(b_j : ℝ) / (k_j : ℝ) ≤ Real.log (9 * (K : ℝ)^2) / ((K / 4 - 1 : ℕ) : ℝ)`! -/
theorem select_sparse_rect {N K : ℕ} (hK : 8 ≤ K) (hN : 1 ≤ N) {v : Point} (hv : v ∈ grid N)
    (A₁ A₂ : Finset Point)
    (hall_sparse : ∀ w ∈ grid N, touch v w → ¬ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K w).card)
    (hocc : ((A₁ ∪ A₂) ∩ blockCells K v).Nonempty) :
    ∃ (r0 r1 c0 c1 : ℕ) (copy : Bool),
      r0 ≤ r1 ∧ c0 ≤ c1 ∧ r1 < N * K ∧ c1 < N * K ∧
      r1 - r0 + 1 ≤ 3 * K ∧ c1 - c0 + 1 ≤ 3 * K ∧
      (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells N K v ∧
      let V := Icc r0 r1 ×ˢ Icc c0 c1
      let A := if copy then A₂ else A₁
      let k := (A ∩ V).card
      let b := (A ∩ artificialCells (N * K) V).card
      1 ≤ k ∧ 100 * k ≤ 9 * K ^ 2 ∧
      k ≤ 2 * (V \ (A ∩ V)).card ∧
      (b : ℝ) / (k : ℝ) ≤ Real.log (9 * (K : ℝ) ^ 2) / ((K / 4 - 1 : ℕ) : ℝ) := by
  obtain ⟨u, hu⟩ := hocc
  have ⟨huA, hu_blk⟩ := mem_inter.mp hu
  have hu_blk' := mem_product.mp hu_blk
  have hu1 := mem_Ico.mp hu_blk'.1; have hu2 := mem_Ico.mp hu_blk'.2
  have hv' := grid_mem.mp hv
  let copy : Bool := decide (u ∉ A₁)
  let A := if copy then A₂ else A₁
  have hu_in_A : u ∈ A := by
    by_cases h1 : u ∈ A₁
    · simp only [A, copy, h1, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [A, copy, h1, not_false_eq_true, decide_true, ↓reduceIte]
      exact (mem_union.mp huA).resolve_left h1
  have hA_sub_U : A ⊆ A₁ ∪ A₂ := by
    dsimp only [A]; split_ifs <;> simp [subset_union_left, subset_union_right]
  -- Define clipped boxes `V_rad (rad)` centered at `u` for `rad = K/2, ..., K/2 + n` where `n = K/4 - 1`!
  let M := N * K
  let r_start := K / 2
  let n_shells := K / 4 - 1
  have hn_pos : 0 < n_shells := by dsimp only [n_shells]; omega
  let r0_fn (rad : ℕ) : ℕ := u.1 - rad
  let r1_fn (rad : ℕ) : ℕ := min (u.1 + rad) (M - 1)
  let c0_fn (rad : ℕ) : ℕ := u.2 - rad
  let c1_fn (rad : ℕ) : ℕ := min (u.2 + rad) (M - 1)
  let boxV (rad : ℕ) : Finset Point := Icc (r0_fn rad) (r1_fn rad) ×ˢ Icc (c0_fn rad) (c1_fn rad)
  -- For `rad ≤ 3 K / 4` (which holds for `rad ≤ r_start + n_shells`), `boxV rad ⊆ nhbdCells N K v`!
  have hbox_in_nhbd : ∀ rad ≤ r_start + n_shells, boxV rad ⊆ nhbdCells N K v := by
    intro rad hrad p hp
    have ⟨hp1, hp2⟩ := mem_product.mp hp
    have hp1' := mem_Icc.mp hp1; have hp2' := mem_Icc.mp hp2
    have hM_pos : 1 ≤ M := Nat.mul_pos hN (by omega)
    have hrad_le : rad < K := by dsimp only [r_start, n_shells] at hrad; omega
    -- Show `w = (p.1 / K, p.2 / K)` is in `grid N` and touches `v`!
    let w : Point := (p.1 / K, p.2 / K)
    have hw_g : w ∈ grid N := by
      refine grid_mem.mpr ⟨Nat.div_lt_of_lt_mul ?_, Nat.div_lt_of_lt_mul ?_⟩
      · have hlt : p.1 < M := by dsimp only [r1_fn] at hp1'; omega
        dsimp only [M] at hlt; linarith
      · have hlt : p.2 < M := by dsimp only [c1_fn] at hp2'; omega
        dsimp only [M] at hlt; linarith
    have hw_t : touch v w := by
      have hdiv_t : ∀ a b c : ℕ, b * K ≤ a → a < (b + 1) * K →
          a - rad ≤ c → c ≤ a + rad → b ≤ c / K + 1 ∧ c / K ≤ b + 1 := by
        intro a b c hba hab h1 h2
        have hc := Nat.div_add_mod c K
        have hmc := Nat.mod_lt c (by omega : 0 < K)
        have hK_mul_comm : K * (c / K) = (c / K) * K := mul_comm K (c / K)
        constructor
        · by_contra hlt
          have hle : c / K + 2 ≤ b := by omega
          have hm := Nat.mul_le_mul_right K hle
          rw [Nat.add_mul] at hm
          omega
        · by_contra hlt
          have hle : b + 2 ≤ c / K := by omega
          have hm := Nat.mul_le_mul_right K hle
          rw [Nat.add_mul] at hm
          have hb1 : (b + 1) * K = b * K + K := by ring
          omega
      have ht1 := hdiv_t u.1 v.1 p.1 hu1.1 hu1.2 hp1'.1 (hp1'.2.trans (min_le_left _ _))
      have ht2 := hdiv_t u.2 v.2 p.2 hu2.1 hu2.2 hp2'.1 (hp2'.2.trans (min_le_left _ _))
      exact ⟨ht1.1, ht1.2, ht2.1, ht2.2⟩
    have hp_blk : p ∈ blockCells K w := by
      have h1 := Nat.div_add_mod p.1 K; have hm1 := Nat.mod_lt p.1 (by omega : 0 < K)
      have h2 := Nat.div_add_mod p.2 K; have hm2 := Nat.mod_lt p.2 (by omega : 0 < K)
      have hc1 : K * (p.1 / K) = (p.1 / K) * K := mul_comm _ _
      have hc2 : K * (p.2 / K) = (p.2 / K) * K := mul_comm _ _
      have hadd1 : (p.1 / K + 1) * K = (p.1 / K) * K + K := by ring
      have hadd2 : (p.2 / K + 1) * K = (p.2 / K) * K + K := by ring
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩,
        mem_Ico.mpr ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩⟩
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw_g, hw_t⟩, hp_blk⟩
  -- Key shell nesting: `artificialCells M (boxV (rad + 1)) ⊆ boxV (rad + 1) \ boxV rad`!
  have hart_sub_shell : ∀ rad : ℕ,
      artificialCells M (boxV (rad + 1)) ⊆ boxV (rad + 1) \ boxV rad := by
    intro rad p hp
    have ⟨hpV, w, hw, hside⟩ := mem_filter.mp hp
    have ⟨hwM, hw_notV⟩ := mem_sdiff.mp hw
    have hwM' := grid_mem.mp hwM
    refine mem_sdiff.mpr ⟨hpV, fun hp_in => ?_⟩
    -- If `p ∈ boxV rad`, then every `strictSide` neighbor `w ∈ grid M` of `p` lies in `boxV (rad + 1)`!
    have hp_in' := mem_product.mp hp_in
    have hp1 := mem_Icc.mp hp_in'.1; have hp2 := mem_Icc.mp hp_in'.2
    rw [strictSide_iff] at hside
    apply hw_notV
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
    · dsimp only [r0_fn, r1_fn, c0_fn, c1_fn] at hp1 hp2 ⊢
      rcases hside with ⟨h | h, he⟩ | ⟨he, h | h⟩ <;> omega
  have hbox_mono : ∀ rad : ℕ, boxV rad ⊆ boxV (rad + 1) := by
    intro rad p hp
    have ⟨hp1, hp2⟩ := mem_product.mp hp
    have hp1' := mem_Icc.mp hp1; have hp2' := mem_Icc.mp hp2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only [r0_fn] at *; omega,
      by dsimp only [r1_fn] at *; omega⟩,
      mem_Icc.mpr ⟨by dsimp only [c0_fn] at *; omega, by dsimp only [c1_fn] at *; omega⟩⟩
  -- Apply `FinalLayer.shell_estimate` to `k j = (A ∩ boxV (r_start + j)).card` and `b j = (A ∩ artificialCells M (boxV (r_start + j + 1))).card`!
  let k_seq : ℕ → ℝ := fun j => ((A ∩ boxV (r_start + j)).card : ℝ)
  let b_seq : ℕ → ℝ := fun j => ((A ∩ artificialCells M (boxV (r_start + j + 1))).card : ℝ)
  have hu_in_box : ∀ rad : ℕ, u ∈ boxV rad := fun rad => by
    have hM1 : u.1 < M := lt_of_lt_of_le hu1.2 (Nat.mul_le_mul_right K (by omega))
    have hM2 : u.2 < M := lt_of_lt_of_le hu2.2 (Nat.mul_le_mul_right K (by omega))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only [r0_fn]; omega, by dsimp only [r1_fn]; omega⟩,
      mem_Icc.mpr ⟨by dsimp only [c0_fn]; omega, by dsimp only [c1_fn]; omega⟩⟩
  have hk_ge_1 : ∀ j ≤ n_shells, (1 : ℝ) ≤ k_seq j := fun j _ => by
    have hpos : 1 ≤ (A ∩ boxV (r_start + j)).card :=
      Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨hu_in_A, hu_in_box _⟩⟩
    dsimp only [k_seq]
    exact_mod_cast hpos
  have hb_le_diff : ∀ j < n_shells, b_seq j ≤ k_seq (j + 1) - k_seq j := by
    intro j _
    have hsub1 : A ∩ artificialCells M (boxV (r_start + j + 1)) ⊆
        (A ∩ boxV (r_start + j + 1)) \ (A ∩ boxV (r_start + j)) := by
      intro p hp
      have ⟨hpA, hpArt⟩ := mem_inter.mp hp
      have hpS := hart_sub_shell (r_start + j) hpArt
      have ⟨hp1, hp0⟩ := mem_sdiff.mp hpS
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hpA, hp1⟩, fun h => hp0 (mem_inter.mp h).2⟩
    have hsub2 : A ∩ boxV (r_start + j) ⊆ A ∩ boxV (r_start + j + 1) :=
      inter_subset_inter_left (hbox_mono _)
    have hcard_le : (A ∩ artificialCells M (boxV (r_start + j + 1))).card ≤
        (A ∩ boxV (r_start + j + 1)).card - (A ∩ boxV (r_start + j)).card := by
      calc _ ≤ ((A ∩ boxV (r_start + j + 1)) \ (A ∩ boxV (r_start + j))).card := card_le_card hsub1
        _ = _ := card_sdiff hsub2
    have hmono_c : (A ∩ boxV (r_start + j)).card ≤ (A ∩ boxV (r_start + j + 1)).card :=
      card_le_card hsub2
    dsimp only [b_seq, k_seq]
    rw [show r_start + (j + 1) = r_start + j + 1 by omega]
    have hreal : ((A ∩ artificialCells M (boxV (r_start + j + 1))).card : ℝ) ≤
        (((A ∩ boxV (r_start + j + 1)).card - (A ∩ boxV (r_start + j)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub hmono_c] at hreal
  obtain ⟨j, hj_lt, hratio⟩ := shell_estimate hn_pos k_seq b_seq hk_ge_1 hb_le_diff
  let rad := r_start + j + 1
  have hrad_le : rad ≤ r_start + n_shells := by omega
  have hV_sub_nhbd : boxV rad ⊆ nhbdCells N K v := hbox_in_nhbd rad hrad_le
  -- Bound `(A ∩ boxV rad).card` using sparsity of every block in `N_v`: `100 * k ≤ 9 * K^2`!
  have hk_sparse_all : ∀ rad' ≤ r_start + n_shells, 100 * (A ∩ boxV rad').card ≤ 9 * K ^ 2 := by
    intro rad' hrad'
    have hsub : A ∩ boxV rad' ⊆ ((grid N).filter (touch v)).biUnion (fun w => (A₁ ∪ A₂) ∩ blockCells K w) := by
      intro p hp
      have ⟨hpA, hpV⟩ := mem_inter.mp hp
      rcases mem_biUnion.mp (hbox_in_nhbd rad' hrad' hpV) with ⟨w, hw, hp_blk⟩
      exact mem_biUnion.mpr ⟨w, hw, mem_inter.mpr ⟨hA_sub_U hpA, hp_blk⟩⟩
    have hpc : ((grid N).filter (touch v)).card ≤ 9 := by
      have hs : (grid N).filter (touch v) ⊆ patch v := fun w hw => patch_mem.mpr (mem_filter.mp hw).2
      calc _ ≤ (patch v).card := card_le_card hs
        _ ≤ 9 := by
          rw [patch, card_product, Nat.card_Icc, Nat.card_Icc]
          exact Nat.mul_le_mul (show v.1 + 1 + 1 - (v.1 - 1) ≤ 3 by omega)
            (show v.2 + 1 + 1 - (v.2 - 1) ≤ 3 by omega)
    have hsum : 100 * (A ∩ boxV rad').card ≤ ∑ w ∈ (grid N).filter (touch v), K ^ 2 := by
      calc 100 * (A ∩ boxV rad').card
          ≤ 100 * ∑ w ∈ (grid N).filter (touch v), ((A₁ ∪ A₂) ∩ blockCells K w).card :=
            Nat.mul_le_mul_left 100 ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ w ∈ (grid N).filter (touch v), 100 * ((A₁ ∪ A₂) ∩ blockCells K w).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ w ∈ (grid N).filter (touch v), K ^ 2 := sum_le_sum fun w hw => by
            have hw' := mem_filter.mp hw
            have hns := hall_sparse w hw'.1 hw'.2
            unfold isDenseCount at hns; omega
    rw [sum_const, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hpc)
  have hk_upper : 100 * (A ∩ boxV rad).card ≤ 9 * K ^ 2 := hk_sparse_all rad hrad_le
  have hk_end_le : k_seq n_shells ≤ 9 * (K : ℝ) ^ 2 := by
    have h1 := hk_sparse_all (r_start + n_shells) le_rfl
    have h2 : (A ∩ boxV (r_start + n_shells)).card ≤ 9 * K ^ 2 := by omega
    dsimp only [k_seq]
    exact_mod_cast h2
  -- Lower bound `|boxV rad| ≥ (K / 2)^2`, hence `k ≤ 2 * (|boxV rad| - k)`!
  have hM_ge : K ≤ M := by calc K = 1 * K := (one_mul K).symm
    _ ≤ N * K := Nat.mul_le_mul_right K hN
  have hM_pos : 1 ≤ M := by omega
  have hrad_ge : K / 2 ≤ rad := by omega
  have hside_lo : ∀ a : ℕ, a < M → K / 2 ≤ min (a + rad) (M - 1) - (a - rad) + 1 := by
    intro a ha; omega
  have hV_card_lo : (K / 2) ^ 2 ≤ (boxV rad).card := by
    have hM1 : u.1 < M := lt_of_lt_of_le hu1.2 (Nat.mul_le_mul_right K (by omega))
    have hM2 : u.2 < M := lt_of_lt_of_le hu2.2 (Nat.mul_le_mul_right K (by omega))
    have h1 : K / 2 ≤ r1_fn rad + 1 - r0_fn rad := by
      have := hside_lo u.1 hM1; dsimp only [r0_fn, r1_fn]; omega
    have h2 : K / 2 ≤ c1_fn rad + 1 - c0_fn rad := by
      have := hside_lo u.2 hM2; dsimp only [c0_fn, c1_fn]; omega
    rw [show (boxV rad).card = (r1_fn rad + 1 - r0_fn rad) * (c1_fn rad + 1 - c0_fn rad) by
      simp only [boxV, card_product, Nat.card_Icc]]
    rw [sq]
    exact Nat.mul_le_mul h1 h2
  have hempty : (A ∩ boxV rad).card ≤ 2 * (boxV rad \ (A ∩ boxV rad)).card := by
    rw [card_sdiff inter_subset_right]
    have h1 : K - 1 ≤ 2 * (K / 2) := by omega
    have h2 : (K - 1) ^ 2 ≤ 4 * (K / 2) ^ 2 := by
      have hm := Nat.mul_le_mul h1 h1
      linarith [show (K - 1) * (K - 1) = (K - 1) ^ 2 by ring,
                show 2 * (K / 2) * (2 * (K / 2)) = 4 * (K / 2) ^ 2 by ring]
    have h3 : 27 * K ^ 2 ≤ 50 * (K - 1) ^ 2 := by
      have hK8 : 8 ≤ K := hK
      set t := K - 8
      have hKt : K = t + 8 := by omega
      have hKt1 : K - 1 = t + 7 := by omega
      rw [hKt1, hKt]
      have hexp1 : 27 * (t + 8) ^ 2 = 27 * t ^ 2 + 432 * t + 1728 := by ring
      have hexp2 : 50 * (t + 7) ^ 2 = 50 * t ^ 2 + 700 * t + 2450 := by ring
      omega
    have hsq : 27 * K ^ 2 ≤ 200 * (K / 2) ^ 2 := by omega
    omega
  have hk_pos : 1 ≤ (A ∩ boxV rad).card :=
    Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨hu_in_A, hu_in_box rad⟩⟩
  have hlog_mono : Real.log (k_seq n_shells) ≤ Real.log (9 * (K : ℝ) ^ 2) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (hk_ge_1 n_shells le_rfl)) hk_end_le
  have hratio' : ((A ∩ artificialCells M (boxV rad)).card : ℝ) / ((A ∩ boxV rad).card : ℝ) ≤
      Real.log (9 * (K : ℝ) ^ 2) / (n_shells : ℝ) := by
    have h1 := hratio.trans (div_le_div_of_nonneg_right hlog_mono (by positivity))
    simpa only [b_seq, k_seq, rad, show r_start + (j + 1) = r_start + j + 1 by omega] using h1
  have hM1 : u.1 < M := lt_of_lt_of_le hu1.2 (Nat.mul_le_mul_right K (by omega))
  have hM2 : u.2 < M := lt_of_lt_of_le hu2.2 (Nat.mul_le_mul_right K (by omega))
  have hrad_le3 : 2 * rad + 1 ≤ 3 * K := by dsimp only [rad, r_start, n_shells]; omega
  refine ⟨r0_fn rad, r1_fn rad, c0_fn rad, c1_fn rad, copy,
    by dsimp only [r0_fn, r1_fn]; omega, by dsimp only [c0_fn, c1_fn]; omega,
    by dsimp only [r1_fn]; omega, by dsimp only [c1_fn]; omega,
    by dsimp only [r0_fn, r1_fn]; omega, by dsimp only [c0_fn, c1_fn]; omega,
    hV_sub_nhbd, hk_pos, hk_upper, hempty, hratio'⟩

/-! ## 5. Explicit Asymptotic Feasibility Theorem (`∃ d₀, ∀ d ≥ d₀`)!

We prove that for all sufficiently large depths `d ≥ d₀`, ALL quantitative inequalities
required by `StrictLayerBoxes.scale` and `StrictBoxSchedule.depth` hold SIMULTANEOUSLY
in both the mixed and sparse rectangle regimes! -/

/-- Exact `loss` parameter matching `StrictLayerBoxes.scale` with `limit = 9 K^2`. -/
def lossOfD (d : ℕ) : ℝ :=
  50 * (3 * (9 * (K_of_d d : ℝ) ^ 2) + 49)

/-- Forward-collision parameters matching SM Section II.C (`α t = log(5/4)/8`, `t = 12 log d`). -/
def forwardAlpha (d : ℕ) : ℝ := log (5 / 4) / (96 * log d)
def forwardT (d : ℕ) : ℝ := 12 * log d

/-- Upper bound on the number of idle wires `|J| ≤ 1060 b d` (SM line 188). -/
def idleBound (b d : ℕ) : ℕ := 1060 * b * d

/-- Upper bound on the per-round forward cost `B` (SM line 247):
`xs.length ≤ 768 b d`, `roots.card ≤ 1 + 192 b d`, `E.card ≤ 2 (120 d K)^2`, `e^{-t} = d^{-12}`. -/
def forwardRoundB (b d : ℕ) : ℝ :=
  (768 * b * d : ℝ) * log (4 / 3) +
  forwardAlpha d * ((1 + 192 * b * d : ℝ) + 2 * ((120 * d * K_of_d d : ℝ) ^ 2) * exp (-(forwardT d)))

/-- Total upper bound on `strictForwardCost` after `g = d / 8` forward groups (SM line 249):
`extra ≤ 1060 b d * log(4/3)` (incomplete group + idle sites), `initial ≤ (120 d K)^2 * log(4/3)`. -/
def forwardCostBound (b d : ℕ) : ℝ :=
  (1060 * b * d : ℝ) * log (4 / 3) +
  (exp (-(forwardAlpha d) * ((d / 8 : ℕ) : ℝ)) * ((120 * d * K_of_d d : ℝ) ^ 2 * log (4 / 3)) +
   forwardRoundB b d / forwardAlpha d)

/-- Elementary bound `exp 1 ≤ 4` from `1 + (-1/2) ≤ exp (-1/2)`! -/
private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith

/-- Elementary constructive proof of `∃ K₀ ≥ 16, ∀ K ≥ K₀, C * (log K)^2 ≤ K`
via `(log K / 3)^3 ≤ (exp (log K / 3))^3 = K`! -/
private lemma exists_nat_mul_log_sq_le (C : ℝ) :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → C * (Real.log (K : ℝ)) ^ 2 ≤ (K : ℝ) := by
  let C' : ℝ := max 1 C
  have hC' : 1 ≤ C' := le_max_left 1 C
  refine ⟨max 16 (Nat.ceil (Real.exp (27 * C'))), le_max_left _ _, fun K hK => ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge_exp : Real.exp (27 * C') ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hK))
  have hlogK_ge : 27 * C' ≤ Real.log (K : ℝ) := by
    calc 27 * C' = Real.log (Real.exp (27 * C')) := (Real.log_exp _).symm
      _ ≤ Real.log (K : ℝ) := Real.log_le_log (Real.exp_pos _) hK_ge_exp
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := by linarith
  -- `(log K / 3) ≤ exp (log K / 3)` ⇒ `(log K)^3 ≤ 27 * K`!
  have hu : Real.log (K : ℝ) / 3 ≤ Real.exp (Real.log (K : ℝ) / 3) := by
    linarith [Real.add_one_le_exp (Real.log (K : ℝ) / 3)]
  have hcube : (Real.log (K : ℝ) / 3) ^ 3 ≤ (K : ℝ) := by
    have hpow := pow_le_pow_left₀ (by positivity) hu 3
    have hexp : (Real.exp (Real.log (K : ℝ) / 3)) ^ 3 = (K : ℝ) := by
      rw [← Real.exp_nat_mul]
      have harg : (3 : ℕ) * (Real.log (K : ℝ) / 3) = Real.log (K : ℝ) := by push_cast; ring
      rw [harg, Real.exp_log hK_pos]
    linarith
  have h27 : (Real.log (K : ℝ)) ^ 3 ≤ 27 * (K : ℝ) := by
    have hdiv : (Real.log (K : ℝ) / 3) ^ 3 = (Real.log (K : ℝ)) ^ 3 / 27 := by ring
    rw [hdiv] at hcube; linarith
  have hmul : 27 * C' * (Real.log (K : ℝ)) ^ 2 ≤ (Real.log (K : ℝ)) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hlogK_ge (sq_nonneg (Real.log (K : ℝ)))
    linarith [show Real.log (K : ℝ) * (Real.log (K : ℝ)) ^ 2 = (Real.log (K : ℝ)) ^ 3 by ring]
  have hC_le : C ≤ C' := le_max_right 1 C
  have hC_mul := mul_le_mul_of_nonneg_right hC_le (sq_nonneg (Real.log (K : ℝ)))
  linarith

/-- Helper: `d^3 * exp(-c * d / log d) → 0` as `d → ∞`, so it is `≤ 1` for large `d`! -/
private lemma exists_d_exp_decay {c : ℝ} (hc : 0 < c) :
    ∃ d₁ : ℕ, 16 ≤ d₁ ∧ ∀ d : ℕ, d₁ ≤ d →
      exp (-c * ((d / 8 : ℕ) : ℝ) / Real.log (d : ℝ)) * ((d : ℝ) ^ 3) ≤ 1 := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_nat_mul_log_sq_le (64 / c)
  refine ⟨max 16 D₀, le_max_left _ _, fun d hd => ?_⟩
  have hd16 : 16 ≤ d := le_trans (le_max_left _ _) hd
  have hdD₀ : D₀ ≤ d := le_trans (le_max_right _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (d : ℝ) := by
    have : Real.exp 1 ≤ (d : ℝ) :=
      exp_one_le_four.trans (by exact_mod_cast (show 4 ≤ d by omega))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hlog_pos : (0 : ℝ) < Real.log (d : ℝ) := by linarith
  have hsq := hbound d hdD₀
  have hd8 : (d : ℝ) / 16 ≤ ((d / 8 : ℕ) : ℝ) := by
    have : d ≤ 16 * (d / 8) := by omega
    have hR : (d : ℝ) ≤ 16 * ((d / 8 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hkey : 3 * Real.log (d : ℝ) ≤ c * ((d / 8 : ℕ) : ℝ) / Real.log (d : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have h1 : 4 * (Real.log (d : ℝ)) ^ 2 ≤ c * ((d : ℝ) / 16) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ c / 16 by positivity)
      have hsimp : (c / 16) * (64 / c * (Real.log (d : ℝ)) ^ 2) = 4 * (Real.log (d : ℝ)) ^ 2 := by
        field_simp [hc.ne']; ring
      rw [hsimp] at this
      linarith
    have h2 : c * ((d : ℝ) / 16) ≤ c * ((d / 8 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hd8 hc.le
    have h3 : 3 * (Real.log (d : ℝ)) ^ 2 ≤ 4 * (Real.log (d : ℝ)) ^ 2 := by
      linarith [sq_nonneg (Real.log (d : ℝ))]
    linarith [show Real.log (d : ℝ) * Real.log (d : ℝ) = (Real.log (d : ℝ)) ^ 2 by ring]
  have hd3 : (d : ℝ) ^ 3 = Real.exp (3 * Real.log (d : ℝ)) := by
    rw [show (3 : ℝ) * Real.log (d : ℝ) = (3 : ℕ) * Real.log (d : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hd_pos]
  rw [hd3, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have hneg : -c * ((d / 8 : ℕ) : ℝ) / Real.log (d : ℝ) = -(c * ((d / 8 : ℕ) : ℝ) / Real.log (d : ℝ)) := by
    ring
  rw [hneg]; linarith

/-- Helper lemma bounding the `b`-independent remainder terms in `exists_d0_feasibility`. -/
private lemma feasibility_rem_terms {d k : ℕ} {c_pen C_b : ℝ}
    (hc_pen : 0 < c_pen) (hCb_pos : 0 < C_b)
    (hd16 : 16 ≤ d) (hk_pos : 1 ≤ k)
    (hK_ge_20 : 20 ≤ K_of_d d)
    (hlogK_ge1 : 1 ≤ log (K_of_d d : ℝ))
    (hK1_ineq : 400000 * (1 + C_b) / c_pen * (log (K_of_d d : ℝ)) ^ 2 ≤ (K_of_d d : ℝ))
    (hdec : exp (-(log (5 / 4) / 96) * ((d / 8 : ℕ) : ℝ) / log (d : ℝ)) * (d : ℝ) ^ 3 ≤ 1)
    (hd_200k : 200000 ≤ c_pen * (d : ℝ)) :
    exp (-(forwardAlpha d) * ((d / 8 : ℕ) : ℝ)) * ((120 * d * K_of_d d : ℝ) ^ 2 * log (4 / 3)) +
    (1 + 2 * ((120 * d * K_of_d d : ℝ) ^ 2) * exp (-(forwardT d))) +
    2 * lossOfD d ≤
    (c_pen / 2) * (d : ℝ) * (k : ℝ) := by
  set K := K_of_d d
  have h43 : (0 : ℝ) < log (4 / 3) := log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_sq : K ^ 2 ≤ 2 * d := K_of_d_sq_le_two_d (by omega)
  have hK2_real : (K : ℝ) ^ 2 ≤ 2 * (d : ℝ) := by exact_mod_cast hK_sq
  have h120_sq : ((120 * (d : ℝ) * (K : ℝ)) ^ 2) ≤ 28800 * (d : ℝ) ^ 3 := by
    have : (120 * (d : ℝ) * (K : ℝ)) ^ 2 = 14400 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hK2_real (show (0 : ℝ) ≤ 14400 * (d : ℝ) ^ 2 by positivity)
    linarith [show 14400 * (d : ℝ) ^ 2 * (2 * (d : ℝ)) = 28800 * (d : ℝ) ^ 3 by ring]
  have hterm1 :
      exp (-(forwardAlpha d) * ((d / 8 : ℕ) : ℝ)) * ((120 * d * K : ℝ) ^ 2 * log (4 / 3)) ≤
      28800 * log (4 / 3) := by
    have harg : -(forwardAlpha d) * ((d / 8 : ℕ) : ℝ) =
        -(log (5 / 4) / 96) * ((d / 8 : ℕ) : ℝ) / log (d : ℝ) := by
      unfold forwardAlpha; ring
    rw [harg]
    calc exp (-(log (5 / 4) / 96) * ((d / 8 : ℕ) : ℝ) / log (d : ℝ)) *
            ((120 * (d : ℝ) * (K : ℝ)) ^ 2 * log (4 / 3))
        ≤ exp (-(log (5 / 4) / 96) * ((d / 8 : ℕ) : ℝ) / log (d : ℝ)) *
            ((28800 * (d : ℝ) ^ 3) * log (4 / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h120_sq h43.le) (exp_pos _).le
      _ = (exp (-(log (5 / 4) / 96) * ((d / 8 : ℕ) : ℝ) / log (d : ℝ)) * (d : ℝ) ^ 3) *
            (28800 * log (4 / 3)) := by ring
      _ ≤ 1 * (28800 * log (4 / 3)) :=
          mul_le_mul_of_nonneg_right hdec (by positivity)
      _ = 28800 * log (4 / 3) := one_mul _
  have hterm2 : 2 * ((120 * d * K : ℝ) ^ 2) * exp (-(forwardT d)) ≤ 1 := by
    have hexp12 : exp (-(forwardT d)) = ((d : ℝ) ^ 12)⁻¹ := by
      unfold forwardT
      rw [exp_neg, show 12 * log (d : ℝ) = (12 : ℕ) * log (d : ℝ) by norm_num,
        exp_nat_mul, exp_log hd_pos]
    rw [hexp12]
    have hd9 : (57600 : ℝ) ≤ (d : ℝ) ^ 9 := by
      have h16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
      have hp : (16 : ℝ) ^ 9 ≤ (d : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) h16 9
      norm_num at hp; linarith
    calc 2 * (120 * (d : ℝ) * (K : ℝ)) ^ 2 * ((d : ℝ) ^ 12)⁻¹
        ≤ 2 * (28800 * (d : ℝ) ^ 3) * ((d : ℝ) ^ 12)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 57600 / (d : ℝ) ^ 9 := by field_simp [hd_pos.ne']; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hd9
  have hK2_o_d : 2 * lossOfD d ≤ (c_pen / 4) * (d : ℝ) := by
    have hK4_le : (K : ℝ) ^ 4 ≤ 4 * (d : ℝ) := by
      have hpred : (K - 1) ^ 4 < d := K_of_d_pred_lt (by omega)
      have hK1_le : K ^ 4 ≤ 4 * (K - 1) ^ 4 := by
        have hm : 19 ≤ K - 1 := by omega
        set m := K - 1
        have hKm : K = m + 1 := by omega
        rw [hKm]
        have hm1 : 1 ≤ m := by omega
        have hm2 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right m hm1
        have hm3 : m ^ 2 ≤ m ^ 3 := by
          have := Nat.mul_le_mul_left (m ^ 2) hm1
          linarith [show m ^ 2 * m = m ^ 3 by ring]
        have hm3' : 19 * m ^ 3 ≤ m ^ 4 := by
          have := Nat.mul_le_mul_right (m ^ 3) hm
          linarith [show m * m ^ 3 = m ^ 4 by ring]
        have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
        omega
      have : K ^ 4 ≤ 4 * d := by omega
      exact_mod_cast this
    have hloss_le : 2 * lossOfD d ≤ 5400 * (K : ℝ) ^ 2 + 4900 := by
      unfold lossOfD
      change 2 * (50 * (3 * (9 * (K : ℝ) ^ 2) + 49)) ≤ 5400 * (K : ℝ) ^ 2 + 4900
      linarith [sq_nonneg (K : ℝ)]
    have h4900 : (4900 : ℝ) ≤ (c_pen / 8) * (d : ℝ) := by linarith
    have h5400 : 5400 * (K : ℝ) ^ 2 ≤ (c_pen / 8) * (d : ℝ) := by
      have hK_ge_big : 172800 / c_pen ≤ (K : ℝ) ^ 2 := by
        have h1 : 400000 / c_pen ≤ (K : ℝ) := by
          have hlogsq : (1 : ℝ) ≤ (log (K : ℝ)) ^ 2 := by
            have := mul_le_mul hlogK_ge1 hlogK_ge1 zero_le_one (by linarith)
            linarith [show log (K : ℝ) * log (K : ℝ) = (log (K : ℝ)) ^ 2 by ring]
          have hprod : (1 : ℝ) ≤ (1 + C_b) * (log (K : ℝ)) ^ 2 := by
            have := mul_le_mul (show (1 : ℝ) ≤ 1 + C_b by linarith) hlogsq zero_le_one (by linarith)
            linarith
          have hdiv1 : 400000 / c_pen ≤ 400000 * (1 + C_b) / c_pen * (log (K : ℝ)) ^ 2 := by
            rw [div_le_iff₀ hc_pen]
            have hsimp : 400000 * (1 + C_b) / c_pen * (log (K : ℝ)) ^ 2 * c_pen =
                400000 * ((1 + C_b) * (log (K : ℝ)) ^ 2) := by
              field_simp [hc_pen.ne']; ring
            linarith
          exact hdiv1.trans hK1_ineq
        have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
        have hK2_ge : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hK_ge1 hK_pos.le
          linarith [show (K : ℝ) * (K : ℝ) = (K : ℝ) ^ 2 by ring]
        have : 172800 / c_pen ≤ 400000 / c_pen :=
          div_le_div_of_nonneg_right (by norm_num) hc_pen.le
        linarith
      have h1 : (172800 / c_pen) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_right hK_ge_big (sq_nonneg (K : ℝ))
        linarith [show (K : ℝ) ^ 2 * (K : ℝ) ^ 2 = (K : ℝ) ^ 4 by ring]
      have h2 : (172800 / c_pen) * (K : ℝ) ^ 2 ≤ 4 * (d : ℝ) := h1.trans hK4_le
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ c_pen / 32 by positivity)
      have hsimp : (c_pen / 32) * (172800 / c_pen * (K : ℝ) ^ 2) = 5400 * (K : ℝ) ^ 2 := by
        field_simp [hc_pen.ne']; ring
      rw [hsimp] at h3
      linarith
    linarith
  have hconst_le : 28800 * log (4 / 3) + 2 ≤ (c_pen / 4) * (d : ℝ) := by
    have h43_le1 : log (4 / 3 : ℝ) ≤ 1 := by
      have : (4 / 3 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      exact (log_le_log (by norm_num) this).trans (by rw [log_exp])
    linarith
  have hk_ge1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hcd_le : (c_pen / 2) * (d : ℝ) ≤ (c_pen / 2) * (d : ℝ) * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hk_ge1R (show (0 : ℝ) ≤ (c_pen / 2) * (d : ℝ) by positivity)
    linarith
  linarith

/-- **EXPLICIT ASYMPTOTIC FEASIBILITY THEOREM (`∃ d₀, ∀ d ≥ d₀`):**
Proves from first principles that there exists an explicit threshold `d₀ ≥ 16` such that
for ALL `d ≥ d₀`:
1. `StrictLayerBoxes.scale` holds for `limit = 9 * (K_of_d d)^2` and `loss = lossOfD d`.
2. `9 * (K_of_d d)^2 ≤ 18 * d` (the `k ≤ 18 d` condition in `StrictMarkedSweep` / `StrictRectanglePaths`).
3. The forward collision parameters satisfy `0 < α ≤ 1` and `α * t = log(5/4)/8`.
4. For EVERY rectangle parameters `(k, b)` arising from EITHER `select_mixed_rect`
   (`K^2 ≤ 200 k ∧ b ≤ 6 K`) OR `select_sparse_rect`
   (`1 ≤ k ∧ (b : ℝ) / k ≤ log (9 K^2) / ((K / 4 - 1 : ℕ) : ℝ)`):
   - `2 * b ≤ k` (the `b ≤ k / 2` hypothesis of Lemma 2!), AND
   - `(idleBound b d : ℝ) * log 2 + forwardCostBound b d + 2 * lossOfD d ≤ swapPenalty (d / 8) k`
     (the exact `StrictBoxSchedule.depth` inequality!)!! -/
theorem exists_d0_feasibility :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      50 * (3 * ((9 * (K_of_d d) ^ 2 : ℕ) : ℝ) + 49) ≤ lossOfD d ∧
      9 * (K_of_d d) ^ 2 ≤ 18 * d ∧
      0 < forwardAlpha d ∧ forwardAlpha d ≤ 1 ∧
      forwardAlpha d * forwardT d = log (5 / 4) / 8 ∧
      ∀ k b : ℕ,
        ((K_of_d d) ^ 2 ≤ 200 * k ∧ b ≤ 6 * K_of_d d) ∨
        (1 ≤ k ∧ (b : ℝ) / (k : ℝ) ≤
          Real.log (9 * (K_of_d d : ℝ) ^ 2) / ((K_of_d d / 4 - 1 : ℕ) : ℝ)) →
        2 * b ≤ k ∧
        (idleBound b d : ℝ) * log 2 + forwardCostBound b d + 2 * lossOfD d ≤
          swapPenalty (d / 8) k := by
  have h54 : (0 : ℝ) < log (5 / 4) := log_pos (by norm_num)
  have h43 : (0 : ℝ) < log (4 / 3) := log_pos (by norm_num)
  have h2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  -- Constant `c_pen := log(5/4) / 2304 > 0` so `swapPenalty (d / 8) k ≥ c_pen * d * k` for `d ≥ 16`.
  let c_pen : ℝ := log (5 / 4) / 2304
  have hc_pen : 0 < c_pen := by unfold c_pen; positivity
  -- Constant `C_b` dominating the `b * d * log d` coefficient:
  let C_b : ℝ := 1060 * log 2 + 1060 * log (4 / 3) + 192 + 768 * log (4 / 3) * (96 / log (5 / 4))
  have hCb_pos : 0 < C_b := by unfold C_b; positivity
  -- Choose `K₁` so that for all `K ≥ K₁`, `(2000 * max 1 C_b / c_pen) * (log K)^2 ≤ K` and `16 ≤ K`.
  obtain ⟨K₁, hK₁_16, hK₁⟩ := exists_nat_mul_log_sq_le (400000 * (1 + C_b) / c_pen)
  -- Choose `d₁` so that `exp(- (log(5/4)/96) * (d/8) / log d) * d^3 ≤ 1`!
  obtain ⟨d₁, hd₁_16, hd₁⟩ := exists_d_exp_decay (c := log (5 / 4) / 96) (by positivity)
  -- Choose `d₂` large enough that `K_of_d d ≥ max K₁ 20`, `d ≥ d₁`, and `O(d^{1/2}) ≤ (c_pen / 2) * d`!
  let K_req := max K₁ 20
  let d_const := Nat.ceil (200000 / c_pen) + 100
  let d₀ := max (max 16 d₁) (max (K_req ^ 4 + 1) d_const)
  refine ⟨d₀, le_trans (le_max_left 16 d₁) (le_max_left _ _), fun d hd => ?_⟩
  have hd16 : 16 ≤ d := le_trans (le_trans (le_max_left 16 d₁) (le_max_left _ _)) hd
  have hd_d1 : d₁ ≤ d := le_trans (le_trans (le_max_right 16 d₁) (le_max_left _ _)) hd
  have hd_K4 : K_req ^ 4 < d := by
    have : K_req ^ 4 + 1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
    omega
  have hd_const : d_const ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  set K := K_of_d d
  have hK_ge_req : K_req ≤ K := le_of_lt (K_of_d_gt_of_pow4_lt hd_K4)
  have hK_ge_K1 : K₁ ≤ K := le_trans (le_max_left _ _) hK_ge_req
  have hK_ge_20 : 20 ≤ K := le_trans (le_max_right _ _) hK_ge_req
  have hK_sq : K ^ 2 ≤ 2 * d := K_of_d_sq_le_two_d (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_ge1 : (1 : ℝ) ≤ log (d : ℝ) := by
    have : exp 1 ≤ (d : ℝ) :=
      exp_one_le_four.trans (by exact_mod_cast (show 4 ≤ d by omega))
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log (d : ℝ) := log_le_log (exp_pos 1) this
  have hlogd_pos : 0 < log (d : ℝ) := by linarith
  have hlogK_ge1 : (1 : ℝ) ≤ log (K : ℝ) := by
    have : exp 1 ≤ (K : ℝ) :=
      exp_one_le_four.trans (by exact_mod_cast (show 4 ≤ K by omega))
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log (K : ℝ) := log_le_log (exp_pos 1) this
  have hlogd_le_4logK : log (d : ℝ) ≤ 4 * log (K : ℝ) := by
    have hpow : (d : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast K_of_d_pow_ge d
    calc log (d : ℝ) ≤ log ((K : ℝ) ^ 4) := log_le_log hd_pos hpow
      _ = 4 * log (K : ℝ) := by rw [log_pow]; norm_num
  have halpha_pos : 0 < forwardAlpha d := by unfold forwardAlpha; positivity
  have halpha_le1 : forwardAlpha d ≤ 1 := by
    unfold forwardAlpha
    rw [div_le_one (by positivity)]
    have h54_lt : log (5 / 4 : ℝ) ≤ 1 := by
      have : (5 / 4 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      exact (log_le_log (by norm_num) this).trans (by rw [log_exp])
    linarith
  have halpha_t : forwardAlpha d * forwardT d = log (5 / 4) / 8 := by
    unfold forwardAlpha forwardT
    field_simp [hlogd_pos.ne']
    ring
  refine ⟨by unfold lossOfD; push_cast; exact le_rfl, K_of_d_nine_sq_le (by omega),
    halpha_pos, halpha_le1, halpha_t, fun k b hcase => ?_⟩
  -- Unify both cases into a single upper bound on `b / k`:
  -- In both cases, `1 ≤ k` and `(b : ℝ) / k ≤ 1200 * log K / K`!
  have hK1_ineq := hK₁ K hK_ge_K1
  have hk_pos : 1 ≤ k := by
    rcases hcase with ⟨hk, _⟩ | ⟨hk, _⟩
    · have hK2_pos : 0 < K ^ 2 := by positivity
      omega
    · exact hk
  have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
  have hbk_bound : (b : ℝ) / (k : ℝ) ≤ 1200 * log (K : ℝ) / (K : ℝ) := by
    rcases hcase with ⟨hk, hb⟩ | ⟨_, hrat⟩
    · have hkR : (K : ℝ) ^ 2 ≤ 200 * (k : ℝ) := by exact_mod_cast hk
      have hbR : (b : ℝ) ≤ 6 * (K : ℝ) := by exact_mod_cast hb
      rw [div_le_div_iff₀ hk_posR hK_pos]
      have hstep1 : (b : ℝ) * (K : ℝ) ≤ 6 * (K : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hbR hK_pos.le
        linarith [show 6 * (K : ℝ) * (K : ℝ) = 6 * (K : ℝ) ^ 2 by ring]
      have hstep2 : 6 * (K : ℝ) ^ 2 ≤ 1200 * (k : ℝ) := by linarith
      have hstep3 : 1200 * (k : ℝ) ≤ 1200 * log (K : ℝ) * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogK_ge1 (show (0 : ℝ) ≤ 1200 * (k : ℝ) by positivity)
        linarith
      linarith
    · have h9K2 : 9 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
        have h9 : (9 : ℝ) ≤ (K : ℝ) ^ 2 := by
          have : 9 ≤ K ^ 2 := by have : 20 * 20 ≤ K * K := Nat.mul_le_mul hK_ge_20 hK_ge_20; rw [sq]; omega
          exact_mod_cast this
        have := mul_le_mul_of_nonneg_right h9 (sq_nonneg (K : ℝ))
        linarith [show (K : ℝ) ^ 2 * (K : ℝ) ^ 2 = (K : ℝ) ^ 4 by ring]
      have hlog9 : log (9 * (K : ℝ) ^ 2) ≤ 4 * log (K : ℝ) := by
        calc log (9 * (K : ℝ) ^ 2) ≤ log ((K : ℝ) ^ 4) := log_le_log (by positivity) h9K2
          _ = 4 * log (K : ℝ) := by rw [log_pow]; norm_num
      have hden_ge : (K : ℝ) / 8 ≤ ((K / 4 - 1 : ℕ) : ℝ) := by
        have : K ≤ 8 * (K / 4 - 1) := by omega
        have hR : (K : ℝ) ≤ 8 * ((K / 4 - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hden_pos : (0 : ℝ) < ((K / 4 - 1 : ℕ) : ℝ) := by linarith
      calc (b : ℝ) / (k : ℝ)
          ≤ log (9 * (K : ℝ) ^ 2) / ((K / 4 - 1 : ℕ) : ℝ) := hrat
        _ ≤ (4 * log (K : ℝ)) / ((K : ℝ) / 8) :=
            div_le_div₀ (by positivity) hlog9 (by positivity) hden_ge
        _ = 32 * log (K : ℝ) / (K : ℝ) := by ring
        _ ≤ 1200 * log (K : ℝ) / (K : ℝ) := by
            apply div_le_div_of_nonneg_right _ hK_pos.le; linarith
  -- Deduce `2 * b ≤ k` from `hbk_bound` and `hK1_ineq`:
  have h2b_le_k : 2 * b ≤ k := by
    have h1 : 2 * (b : ℝ) ≤ (k : ℝ) := by
      have hratio_half : 1200 * log (K : ℝ) / (K : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog_le_sq : log (K : ℝ) ≤ (log (K : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlogK_ge1 (show (0 : ℝ) ≤ log (K : ℝ) by linarith)
          linarith [show log (K : ℝ) * log (K : ℝ) = (log (K : ℝ)) ^ 2 by ring]
        have h54_lt : log (5 / 4 : ℝ) ≤ 1 := by
          have : (5 / 4 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
          exact (log_le_log (by norm_num) this).trans (by rw [log_exp])
        have hc_le : c_pen ≤ 1 := by dsimp only [c_pen]; linarith
        have hbig : 2400 ≤ 400000 * (1 + C_b) / c_pen := by
          rw [le_div_iff₀ hc_pen]
          have : 2400 * c_pen ≤ 2400 := by linarith
          have : 400000 ≤ 400000 * (1 + C_b) := by linarith
          linarith
        have hstep1 : 2400 * log (K : ℝ) ≤ 2400 * (log (K : ℝ)) ^ 2 := by linarith
        have hstep2 : 2400 * (log (K : ℝ)) ^ 2 ≤ 400000 * (1 + C_b) / c_pen * (log (K : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hbig (sq_nonneg _)
        linarith
      have := hbk_bound.trans hratio_half
      rw [div_le_iff₀ hk_posR] at this
      linarith
    exact_mod_cast h1
  refine ⟨h2b_le_k, ?_⟩
  -- Now prove the full `StrictBoxSchedule.depth` inequality!
  -- Step A: Lower bound on `swapPenalty (d / 8) k`:
  have hpen_lo : c_pen * (d : ℝ) * (k : ℝ) ≤ swapPenalty (d / 8) k := by
    unfold swapPenalty c_pen
    have hd8 : (d : ℝ) / 16 ≤ ((d / 8 : ℕ) : ℝ) := by
      have : d ≤ 16 * (d / 8) := by omega
      have hR : (d : ℝ) ≤ 16 * ((d / 8 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have := mul_le_mul_of_nonneg_left hd8 (show (0 : ℝ) ≤ log (5 / 4) / 144 by positivity)
    have := mul_le_mul_of_nonneg_right this hk_posR.le
    linarith
  -- Step B: Bound the `b * d * log d` terms by `(c_pen / 2) * d * k`!
  have hb_terms :
      (idleBound b d : ℝ) * log 2 +
      (1060 * b * d : ℝ) * log (4 / 3) +
      ((768 * b * d : ℝ) * log (4 / 3) / forwardAlpha d + (192 * b * d : ℝ)) ≤
      (c_pen / 2) * (d : ℝ) * (k : ℝ) := by
    have hcoeff :
        (idleBound b d : ℝ) * log 2 +
        (1060 * b * d : ℝ) * log (4 / 3) +
        ((768 * b * d : ℝ) * log (4 / 3) / forwardAlpha d + (192 * b * d : ℝ)) ≤
        C_b * (b : ℝ) * (d : ℝ) * log (d : ℝ) := by
      have hdiv_a : (768 * b * d : ℝ) * log (4 / 3) / forwardAlpha d =
          (768 * log (4 / 3) * (96 / log (5 / 4))) * (b : ℝ) * (d : ℝ) * log (d : ℝ) := by
        unfold forwardAlpha; field_simp [h54.ne', hlogd_pos.ne']; ring
      rw [hdiv_a]
      unfold idleBound C_b
      push_cast
      have hbd_nn : 0 ≤ (b : ℝ) * (d : ℝ) := by positivity
      have h1 : (1060 * (b : ℝ) * (d : ℝ)) * log 2 ≤ (1060 * log 2) * (b : ℝ) * (d : ℝ) * log (d : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogd_ge1 (show (0 : ℝ) ≤ 1060 * log 2 * ((b : ℝ) * (d : ℝ)) by positivity)
        linarith
      have h2' : (1060 * (b : ℝ) * (d : ℝ)) * log (4 / 3) ≤ (1060 * log (4 / 3)) * (b : ℝ) * (d : ℝ) * log (d : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogd_ge1 (show (0 : ℝ) ≤ 1060 * log (4 / 3) * ((b : ℝ) * (d : ℝ)) by positivity)
        linarith
      have h3 : 192 * (b : ℝ) * (d : ℝ) ≤ 192 * (b : ℝ) * (d : ℝ) * log (d : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogd_ge1 (show (0 : ℝ) ≤ 192 * ((b : ℝ) * (d : ℝ)) by positivity)
        linarith
      linarith
    apply hcoeff.trans
    have hb_le' : (b : ℝ) ≤ (1200 * log (K : ℝ) / (K : ℝ)) * (k : ℝ) :=
      (div_le_iff₀ hk_posR).mp hbk_bound
    calc C_b * (b : ℝ) * (d : ℝ) * log (d : ℝ)
        ≤ C_b * ((1200 * log (K : ℝ) / (K : ℝ)) * (k : ℝ)) * (d : ℝ) * (4 * log (K : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hb_le' hCb_pos.le
          have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
          exact mul_le_mul h2 hlogd_le_4logK hlogd_pos.le (by positivity)
      _ = (4800 * C_b * (log (K : ℝ)) ^ 2 / (K : ℝ)) * (d : ℝ) * (k : ℝ) := by ring
      _ ≤ (c_pen / 2) * (d : ℝ) * (k : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hk_posR.le
          apply mul_le_mul_of_nonneg_right _ hd_pos.le
          rw [div_le_iff₀ hK_pos]
          have h4800 : 4800 * C_b ≤ (c_pen / 2) * (400000 * (1 + C_b) / c_pen) := by
            have hsimp : (c_pen / 2) * (400000 * (1 + C_b) / c_pen) = 200000 * (1 + C_b) := by
              field_simp [hc_pen.ne']; ring
            rw [hsimp]; linarith
          have hstep1 := mul_le_mul_of_nonneg_right h4800 (sq_nonneg (log (K : ℝ)))
          have hstep2 := mul_le_mul_of_nonneg_left hK1_ineq (show (0 : ℝ) ≤ c_pen / 2 by positivity)
          linarith
  -- Step C: Bound the remaining `b`-independent terms via `feasibility_rem_terms`!
  have hd_200k : 200000 ≤ c_pen * (d : ℝ) := by
    have hceil := Nat.le_ceil (200000 / c_pen)
    have hd_ge : 200000 / c_pen ≤ (d : ℝ) :=
      hceil.trans (by exact_mod_cast (show Nat.ceil (200000 / c_pen) ≤ d by dsimp only [d_const] at hd_const; omega))
    rw [mul_comm]; exact (div_le_iff₀ hc_pen).mp hd_ge
  have hrem_terms := feasibility_rem_terms hc_pen hCb_pos hd16 hk_pos hK_ge_20 hlogK_ge1
    hK1_ineq (hd₁ d hd_d1) hd_200k
  -- Assemble `forwardCostBound` and combine Steps A, B, C!
  have hsplit_B :
      forwardRoundB b d / forwardAlpha d =
      (768 * b * d : ℝ) * log (4 / 3) / forwardAlpha d +
      (192 * b * d : ℝ) +
      (1 + 2 * ((120 * d * K : ℝ) ^ 2) * exp (-(forwardT d))) := by
    unfold forwardRoundB
    rw [add_div, mul_div_cancel_left₀ _ halpha_pos.ne']
    ring
  unfold forwardCostBound
  rw [hsplit_B]
  linarith

end
end Paper.Seeded.CoarseGrid
