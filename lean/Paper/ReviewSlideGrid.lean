import Paper.CycleCircuitLocal

/-!
# Balanced cells for an arbitrary positive block width in cells

This is the variable-width version of the square coarse grid.
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section


def count (L d K : ℕ) := L / (20*d*K)

/-- When `N = ⌊L / (20 d K)⌋ ≥ 1`, the cell width `q = L / (N K)` satisfies `20 d ≤ q < 40 d`,
so every balanced cell interval has length `q` or `q + 1 ∈ [20 d, 40 d]`! -/
theorem cell_width_bounds {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K) :
    20 * d ≤ L / (count L d K * K) ∧
    L / (count L d K * K) + 1 ≤ 40 * d := by
  set N := count L d K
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
def siteCell (L d K : ℕ) (x : Site L) : Point :=
  let M := count L d K * K
  (axisIndex L M x.1.1, axisIndex L M x.2.1)

/-- Coarse block coordinate `(b_r, b_c) ∈ grid N` of physical site `x : Site L`. -/
def block (L d K : ℕ) (x : Site L) : Point :=
  let c := siteCell L d K x
  (c.1 / K, c.2 / K)

/-- Block containing cell `u : Point`. -/
def cellBlock (K : ℕ) (u : Point) : Point :=
  (u.1 / K, u.2 / K)

/-- Physical sites belonging to coarse cell `u`. -/
def cellSites (L d K : ℕ) (u : Point) : Finset (Site L) :=
  univ.filter fun x => siteCell L d K x = u

/-- Physical sites belonging to coarse block `v`. -/
def blockSites (L d K : ℕ) (v : Point) : Finset (Site L) :=
  univ.filter fun x => block L d K x = v

theorem siteCell_in_grid {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K) (x : Site L) :
    siteCell L d K x ∈ grid (count L d K * K) := by
  have hM : 0 < count L d K * K := Nat.mul_pos hN hK
  have hq : 0 < L / (count L d K * K) := by
    have := (cell_width_bounds hd hK hN).1; omega
  exact grid_mem.mpr ⟨axisIndex_lt hM hq x.1.2, axisIndex_lt hM hq x.2.2⟩

theorem block_in_grid {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K) (x : Site L) :
    block L d K x ∈ grid (count L d K) := by
  have hc := grid_mem.mp (siteCell_in_grid hd hK hN x)
  exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.div_lt_of_lt_mul (by linarith)⟩

theorem block_eq_cellBlock (L d K : ℕ) (x : Site L) :
    block L d K x = cellBlock K (siteCell L d K x) := rfl

/-- Exact site-count bound per coarse cell: `(20 d)^2 ≤ |cellSites L d K u| ≤ (40 d)^2`. -/
theorem cellSites_card_bounds {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    {u : Point} (hu : u ∈ grid (count L d K * K)) :
    (20 * d) ^ 2 ≤ (cellSites L d K u).card ∧ (cellSites L d K u).card ≤ (40 * d) ^ 2 := by
  set M := count L d K * K
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hq : 0 < L / M := by omega
  have hu' := grid_mem.mp hu
  let I1 := Ico (axisStart L M u.1) (axisStart L M (u.1 + 1))
  let I2 := Ico (axisStart L M u.2) (axisStart L M (u.2 + 1))
  have hcard : (cellSites L d K u).card = (I1 ×ˢ I2).card := by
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

theorem non_touch_blocks_dist_gt_2d {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    {x y : Site L} (hnt : ¬ touch (block L d K x) (block L d K y)) :
    2 * d < gridDist x y := by
  set M := count L d K * K
  have hM : 0 < M := Nat.mul_pos hN hK
  have hq_lo : 20 * d ≤ L / M := (cell_width_bounds hd hK hN).1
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
  have hor : (block L d K x).1 + 2 ≤ (block L d K y).1 ∨
      (block L d K y).1 + 2 ≤ (block L d K x).1 ∨
      (block L d K x).2 + 2 ≤ (block L d K y).2 ∨
      (block L d K y).2 + 2 ≤ (block L d K x).2 := by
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
to the concrete coarse block map `block L d K`! -/
theorem circuit_block_localMoments {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    LocalMoments (block L d K) (walsh (circuitBorn L d U)) :=
  circuit_localMoments L d U (block L d K) (fun _ _ => non_touch_blocks_dist_gt_2d hd hK hN)

/-- Upper bound on the per-round forward cost `B` (SM line 247):
`xs.length ≤ 768 b d`, `roots.card ≤ 1 + 192 b d`, `E.card ≤ 2 (120 d K)^2`, `e^{-t} = d^{-12}`. -/
def forwardRoundB (b d K : ℕ) : ℝ :=
  (768 * b * d : ℝ) * log (4 / 3) +
  forwardAlpha d * ((1 + 192 * b * d : ℝ) + 2 * ((120 * d * K : ℝ) ^ 2) * exp (-(forwardT d)))

/-- Total upper bound on `strictForwardCost` after `g = d / 8` forward groups (SM line 249):
`extra ≤ 1060 b d * log(4/3)` (incomplete group + idle sites), `initial ≤ (120 d K)^2 * log(4/3)`. -/
def forwardCostBound (b d K : ℕ) : ℝ :=
  (1060 * b * d : ℝ) * log (4 / 3) +
  (exp (-(forwardAlpha d) * ((d / 8 : ℕ) : ℝ)) * ((120 * d * K : ℝ) ^ 2 * log (4 / 3)) +
   forwardRoundB b d K / forwardAlpha d)

end
end Paper.ReviewSlide
