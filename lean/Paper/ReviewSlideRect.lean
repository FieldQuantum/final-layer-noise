import Paper.ReviewSlideGrid

/-!
# Physical rectangles and the artificial boundary in a variable-width tiling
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

/-- Physical sites of a cell rectangle `Icc r0 r1 ×ˢ Icc c0 c1 ⊆ grid (N * K)` -/
def physRect (L d K r0 r1 c0 c1 : ℕ) : Finset (Site L) :=
  let M := count L d K * K
  univ.filter fun x =>
    axisStart L M r0 ≤ x.1.1 ∧ x.1.1 < axisStart L M (r1 + 1) ∧
    axisStart L M c0 ≤ x.2.1 ∧ x.2.1 < axisStart L M (c1 + 1)

theorem physRect_eq_boxSites {L d K r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K) :
    let M := count L d K * K
    physRect L d K r0 r1 c0 c1 =
      boxSites L (axisStart L M r0) (axisStart L M (r1 + 1) - 1)
                 (axisStart L M c0) (axisStart L M (c1 + 1) - 1) := by
  set M := count L d K * K
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hpos1 : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
  have hpos2 : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
  ext x; simp only [physRect, boxSites, mem_filter, mem_univ, true_and]
  dsimp only [M] at hpos1 hpos2 ⊢
  omega

/-- Physical sites of a cell rectangle equal the union of its `cellSites` -/
theorem physRect_eq_biUnion_cells {L d K r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K) :
    physRect L d K r0 r1 c0 c1 = (Icc r0 r1 ×ˢ Icc c0 c1).biUnion (cellSites L d K) := by
  let M := count L d K * K
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hq : 0 < L / M := by omega
  ext x
  simp only [physRect, mem_filter, mem_univ, true_and, mem_biUnion, cellSites, mem_product, mem_Icc]
  have hspec1 := axisIndex_spec hM hq x.1.2
  have hspec2 := axisIndex_spec hM hq x.2.2
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨siteCell L d K x, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    · exact Classical.byContradiction fun hlt => by
        have hm := axisStart_mono (L := L) (M := M) (show (siteCell L d K x).1 + 1 ≤ r0 by omega)
        change axisStart L M (axisIndex L M x.1.1 + 1) ≤ axisStart L M r0 at hm
        dsimp only [M] at hspec1 hm; omega
    · exact Classical.byContradiction fun hgt => by
        have hm := axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ (siteCell L d K x).1 by omega)
        change axisStart L M (r1 + 1) ≤ axisStart L M (axisIndex L M x.1.1) at hm
        dsimp only [M] at hspec1 hm; omega
    · exact Classical.byContradiction fun hlt => by
        have hm := axisStart_mono (L := L) (M := M) (show (siteCell L d K x).2 + 1 ≤ c0 by omega)
        change axisStart L M (axisIndex L M x.2.1 + 1) ≤ axisStart L M c0 at hm
        dsimp only [M] at hspec2 hm; omega
    · exact Classical.byContradiction fun hgt => by
        have hm := axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ (siteCell L d K x).2 by omega)
        change axisStart L M (c1 + 1) ≤ axisStart L M (axisIndex L M x.2.1) at hm
        dsimp only [M] at hspec2 hm; omega
  · rintro ⟨u, ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩, hcell⟩
    have hc1 : axisIndex L M x.1.1 = u.1 := congrArg Prod.fst hcell
    have hc2 : axisIndex L M x.2.1 = u.2 := congrArg Prod.snd hcell
    rw [hc1] at hspec1; rw [hc2] at hspec2
    have hm1 := axisStart_mono (L := L) (M := M) hu1a
    have hm2 := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm3 := axisStart_mono (L := L) (M := M) hu2a
    have hm4 := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    exact ⟨hm1.trans hspec1.1, lt_of_lt_of_le hspec1.2 hm2,
           hm3.trans hspec2.1, lt_of_lt_of_le hspec2.2 hm4⟩

/-- Physical bounds of a single cell `cellSites L d K u`. -/
theorem cellSites_eq_boxSites {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K) (u : Point) :
    let M := count L d K * K
    cellSites L d K u =
      boxSites L (axisStart L M u.1) (axisStart L M (u.1 + 1) - 1)
                 (axisStart L M u.2) (axisStart L M (u.2 + 1) - 1) := by
  have h1 := physRect_eq_boxSites (L := L) (d := d) (r0 := u.1) (r1 := u.1) (c0 := u.2) (c1 := u.2) hd hK hN
  have h2 := physRect_eq_biUnion_cells (L := L) (d := d) (r0 := u.1) (r1 := u.1) (c0 := u.2) (c1 := u.2) hd hK hN
  have hsing : Icc u.1 u.1 ×ˢ Icc u.2 u.2 = {u} := by
    ext p; simp [Prod.ext_iff]
  rw [hsing, Finset.singleton_biUnion] at h2
  exact h2.symm.trans h1
/-- **Exact Decomposition of `Pstar` into `≤ 4 * b` Side Intervals of Length `≤ 45 * d`:**
Given a cell rectangle `V_cells = Icc r0 r1 ×ˢ Icc c0 c1 ⊆ grid (N * K)` and occupied cells
`A_cells ⊆ V_cells`, let `b = (A_cells ∩ artificialCells (N * K) V_cells).card`,
`V = physRect L d K r0 r1 c0 c1`, `A_star = A_cells.biUnion (cellSites L d K)`.
Then for `d ≥ 2`, `Pstar V A_star d` is an EXACT union of a set `Is` of `≤ 4 * b` side intervals
on the 4 sides of `V`, each of length `≤ 45 * d` -/
theorem Pstar_eq_biUnion_sideIntervals {L d K r0 r1 c0 c1 : ℕ}
    (hd : 2 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1) :
    let M := count L d K * K
    let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
    let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
    let V := physRect L d K r0 r1 c0 c1
    let A_star := A_cells.biUnion (cellSites L d K)
    let b := (A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)).card
    ∃ Is : Finset (SideInterval L),
      Is.card ≤ 4 * b ∧
      Pstar V A_star d = Is.biUnion SideInterval.sites ∧
      (∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1)) ∧
      (∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) := by
  set M := count L d K * K
  set x0 := axisStart L M r0
  set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0
  set y1 := axisStart L M (c1 + 1) - 1
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega) hK hN
  have hq : 0 < L / M := by omega
  have hx1_pos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
  have hy1_pos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
  have hx01 : x0 ≤ x1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hmul : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0, x1]; omega
  have hy01 : y0 ≤ y1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hmul : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [y0, y1]; omega
  have hx1L : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    dsimp only [x1]; omega
  have hy1L : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    dsimp only [y1]; omega
  have hV_box : physRect L d K r0 r1 c0 c1 = boxSites L x0 x1 y0 y1 :=
    physRect_eq_boxSites (by omega) hK hN
  -- For each cell `u` and each of the 4 sides `s ∈ Fin 4`, build the exact interval of sites on side `s`
  -- within `gridDist ≤ 2 d + 1` of `cellSites L d K u` (when side `s` is artificial AND within reach!).
  let B_art := A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)
  -- Helper: check if side `s` is artificial and within `2 d + 1` of cell `u`:
  let ux0 (u : Point) := axisStart L M u.1
  let ux1 (u : Point) := axisStart L M (u.1 + 1) - 1
  let uy0 (u : Point) := axisStart L M u.2
  let uy1 (u : Point) := axisStart L M (u.2 + 1) - 1
  let sideActive (s : Fin 4) : Prop :=
    match s.1 with
    | 0 => 0 < x0
    | 1 => x1 + 1 < L
    | 2 => 0 < y0
    | _ => y1 + 1 < L
  let sidePerpDist (u : Point) (s : Fin 4) : ℕ :=
    match s.1 with
    | 0 => distToIcc x0 (ux0 u) (ux1 u)
    | 1 => distToIcc x1 (ux0 u) (ux1 u)
    | 2 => distToIcc y0 (uy0 u) (uy1 u)
    | _ => distToIcc y1 (uy0 u) (uy1 u)
  let mkInt (u : Point) (s : Fin 4) : SideInterval L :=
    let rem := 2 * d + 1 - sidePerpDist u s
    match s.1 with
    | 0 => ⟨true, x0, max y0 (uy0 u - rem), min y1 (uy1 u + rem)⟩
    | 1 => ⟨true, x1, max y0 (uy0 u - rem), min y1 (uy1 u + rem)⟩
    | 2 => ⟨false, y0, max x0 (ux0 u - rem), min x1 (ux1 u + rem)⟩
    | _ => ⟨false, y1, max x0 (ux0 u - rem), min x1 (ux1 u + rem)⟩
  let validPair (us : Point × Fin 4) : Prop :=
    sideActive us.2 ∧ sidePerpDist us.1 us.2 ≤ 2 * d + 1
  let Is : Finset (SideInterval L) :=
    ((B_art ×ˢ (univ : Finset (Fin 4))).filter validPair).image (fun us => mkInt us.1 us.2)
  have hcell_bounds : ∀ u ∈ Icc r0 r1 ×ˢ Icc c0 c1,
      x0 ≤ ux0 u ∧ ux0 u ≤ ux1 u ∧ ux1 u ≤ x1 ∧ ux1 u - ux0 u + 1 ≤ 40 * d ∧
      y0 ≤ uy0 u ∧ uy0 u ≤ uy1 u ∧ uy1 u ≤ y1 ∧ uy1 u - uy0 u + 1 ≤ 40 * d := by
    intro u hu
    have ⟨hu1, hu2⟩ := mem_product.mp hu
    have hu1' := mem_Icc.mp hu1; have hu2' := mem_Icc.mp hu2
    have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
    have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
    have hm1 := axisStart_mono (L := L) (M := M) hu1'.1
    have hm2 := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm3 := axisStart_mono (L := L) (M := M) hu2'.1
    have hm4 := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    dsimp only [x0, x1, y0, y1, ux0, ux1, uy0, uy1]
    split_ifs at hstep1 hstep2 <;> omega
  -- Key fact: if `u ∈ A_cells` is within `2 d + 1` of an artificial side `s` of `V`, then `u ∈ B_art`!
  have hu_in_art : ∀ u ∈ A_cells, ∀ s : Fin 4, validPair (u, s) → u ∈ B_art := by
    intro u hu s ⟨hact, hdist⟩
    refine mem_inter.mpr ⟨hu, mem_filter.mpr ⟨hA_sub hu, ?_⟩⟩
    have hu_rect := mem_product.mp (hA_sub hu)
    have hu1 := mem_Icc.mp hu_rect.1; have hu2 := mem_Icc.mp hu_rect.2
    have hcb := hcell_bounds u (hA_sub hu)
    -- Any cell not touching side `s` has distance `≥ 20 * d > 2 * d + 1` from side `s`!
    fin_cases s
    · -- Top (`0 < x0` ⇒ `0 < r0`, and `u.1 = r0` else `ux0 u - x0 ≥ 20 d > 2 d + 1`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hr0_pos : 0 < r0 := Classical.byContradiction fun h0 => by
        have hr0 : r0 = 0 := by omega
        have hx0_zero : x0 = 0 := by dsimp only [x0]; rw [hr0, axisStart_zero]
        omega
      have hur : u.1 = r0 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ u.1 by omega)
        have h1 : 1 * (L / M) ≤ (u.1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ ux0 u - x0 := by dsimp only [ux0, x0]; omega
        omega
      refine ⟨(r0 - 1, u.2), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; left; exact ⟨Or.inr (by omega), rfl⟩
    · -- Bottom (`x1 + 1 < L` ⇒ `r1 + 1 < M`, and `u.1 = r1`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hr1_lt : r1 + 1 < M := Classical.byContradiction fun hge => by
        have hr1 : r1 + 1 = M := by omega
        have hL : axisStart L M (r1 + 1) = L := by rw [hr1, axisStart_end hM]
        dsimp only [x1] at hact; omega
      have hur : u.1 = r1 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
        have h1 : 1 * (L / M) ≤ (r1 + 1 - (u.1 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ axisStart L M (r1 + 1) - axisStart L M (u.1 + 1) := by omega
        dsimp only [x1, ux1] at hdist; omega
      refine ⟨(r1 + 1, u.2), mem_sdiff.mpr ⟨grid_mem.mpr ⟨hr1_lt, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; left; exact ⟨Or.inl (by omega), rfl⟩
    · -- Left (`0 < y0` ⇒ `0 < c0`, and `u.2 = c0`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hc0_pos : 0 < c0 := Classical.byContradiction fun h0 => by
        have hc0 : c0 = 0 := by omega
        have hy0_zero : y0 = 0 := by dsimp only [y0]; rw [hc0, axisStart_zero]
        omega
      have huc : u.2 = c0 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ u.2 by omega)
        have h1 : 1 * (L / M) ≤ (u.2 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ uy0 u - y0 := by dsimp only [uy0, y0]; omega
        omega
      refine ⟨(u.1, c0 - 1), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; right; exact ⟨rfl, Or.inr (by omega)⟩
    · -- Right (`y1 + 1 < L` ⇒ `c1 + 1 < M`, and `u.2 = c1`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hc1_lt : c1 + 1 < M := Classical.byContradiction fun hge => by
        have hc1 : c1 + 1 = M := by omega
        have hL : axisStart L M (c1 + 1) = L := by rw [hc1, axisStart_end hM]
        dsimp only [y1] at hact; omega
      have huc : u.2 = c1 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
        have h1 : 1 * (L / M) ≤ (c1 + 1 - (u.2 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ axisStart L M (c1 + 1) - axisStart L M (u.2 + 1) := by omega
        dsimp only [y1, uy1] at hdist; omega
      refine ⟨(u.1, c1 + 1), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, hc1_lt⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; right; exact ⟨rfl, Or.inl (by omega)⟩
  -- Prove the 4 required properties of `Is`!
  refine ⟨Is, ?_, ?_, ?_, ?_⟩
  · -- `Is.card ≤ 4 * B_art.card`
    calc Is.card ≤ ((B_art ×ˢ (univ : Finset (Fin 4))).filter validPair).card := card_image_le
      _ ≤ (B_art ×ˢ (univ : Finset (Fin 4))).card := card_le_card (filter_subset _ _)
      _ = B_art.card * 4 := by simp [card_product]
      _ = 4 * B_art.card := mul_comm _ _
  · -- Exact equality `Pstar V A_star d = Is.biUnion SideInterval.sites`!
    ext p
    simp only [Pstar, mem_filter, hV_box, artSides_boxSites_iff hx01 hy01 hx1L hy1L, mem_biUnion]
    constructor
    · rintro ⟨⟨hpV, hside_p⟩, a, ⟨u, huA, hau⟩, hpa⟩
      rw [cellSites_eq_boxSites (by omega) hK hN u] at hau
      have hau' := (mem_filter.mp hau).2
      have hpV' := (mem_filter.mp hpV).2
      rw [gridDist_eq_natDist] at hpa
      have hcb := hcell_bounds u (hA_sub huA)
      have hdx : distToIcc p.1.1 (ux0 u) (ux1 u) ≤ natDist p.1.1 a.1.1 :=
        distToIcc_le_natDist hau'.1 hau'.2.1
      have hdy : distToIcc p.2.1 (uy0 u) (uy1 u) ≤ natDist p.2.1 a.2.1 :=
        distToIcc_le_natDist hau'.2.2.1 hau'.2.2.2
      -- Pick the active side `s : Fin 4` containing `p`!
      have hex_s : ∃ s : Fin 4, validPair (u, s) ∧ p ∈ (mkInt u s).sites := by
        rcases hside_p with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h0, he⟩ | ⟨h1, he⟩
        · refine ⟨0, ⟨h0, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
            max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdx hpa; omega
        · refine ⟨1, ⟨h1, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
            max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdx hpa; omega
        · refine ⟨2, ⟨h0, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte, max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdy hpa; omega
        · refine ⟨3, ⟨h1, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte, max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdy hpa; omega
      obtain ⟨s, hval, hpI⟩ := hex_s
      refine ⟨mkInt u s, mem_image.mpr ⟨(u, s), mem_filter.mpr
        ⟨mem_product.mpr ⟨hu_in_art u huA s hval, mem_univ s⟩, hval⟩, rfl⟩, hpI⟩
    · rintro ⟨I, hI, hpI⟩
      rcases mem_image.mp hI with ⟨⟨u, s⟩, hus, rfl⟩
      have ⟨hus_prod, hact, hperp⟩ := mem_filter.mp hus
      have hu_art := (mem_product.mp hus_prod).1
      have huA : u ∈ A_cells := (mem_inter.mp hu_art).1
      have hcb := hcell_bounds u (hA_sub huA)
      -- Construct the exact witness `a ∈ cellSites L d K u` minimizing `gridDist p a`!
      obtain ⟨ar, har0, har1, har_dist⟩ := exists_in_Icc_natDist_eq (c := p.1.1) hcb.2.1
      obtain ⟨ac, hac0, hac1, hac_dist⟩ := exists_in_Icc_natDist_eq (c := p.2.1) hcb.2.2.2.2.2.1
      let a : Site L := (⟨ar, by omega⟩, ⟨ac, by omega⟩)
      have ha_cell : a ∈ cellSites L d K u := by
        rw [cellSites_eq_boxSites (by omega) hK hN u]
        exact mem_filter.mpr ⟨mem_univ _, har0, har1, hac0, hac1⟩
      have hp_dist : gridDist p a = distToIcc p.1.1 (ux0 u) (ux1 u) + distToIcc p.2.1 (uy0 u) (uy1 u) := by
        rw [gridDist_eq_natDist]; dsimp only [a]; rw [har_dist, hac_dist]
      fin_cases s
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
          max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inl ⟨hact, hpI.1⟩⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
          max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inr (Or.inl ⟨hact, hpI.1⟩)⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
          ↓reduceIte, max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inr (Or.inr (Or.inl ⟨hact, hpI.1⟩))⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
          ↓reduceIte, max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inr (Or.inr (Or.inr ⟨hact, hpI.1⟩))⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
  · -- Each `I ∈ Is` lies on one of the 4 sides `{x0, x1}` or `{y0, y1}`
    intro I hI
    rcases mem_image.mp hI with ⟨⟨u, s⟩, _, rfl⟩
    fin_cases s <;> dsimp only [mkInt] <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      first | exact Or.inl rfl | exact Or.inr rfl
  · -- Each `I ∈ Is` has `fixed < L`, `a0 ≤ a1 < L`, and length `≤ 45 * d`!
    intro I hI
    rcases mem_image.mp hI with ⟨⟨u, s⟩, hus, rfl⟩
    have ⟨hus_prod, _, hperp⟩ := mem_filter.mp hus
    have huA : u ∈ A_cells := (mem_inter.mp (mem_product.mp hus_prod).1).1
    have ⟨hx0u, hux01, hux1, huxlen, hy0u, huy01, huy1, huylen⟩ := hcell_bounds u (hA_sub huA)
    have hclip : ∀ (lo hi a b rem : ℕ), lo ≤ a → a ≤ b → b ≤ hi → hi < L →
        b - a + 1 ≤ 40 * d → rem ≤ 2 * d + 1 →
        max lo (a - rem) ≤ min hi (b + rem) ∧ min hi (b + rem) < L ∧
        min hi (b + rem) - max lo (a - rem) + 1 ≤ 45 * d := fun lo hi a b rem h1 h2 h3 h4 h5 h6 => by
      refine ⟨by omega, by omega, ?_⟩
      have hle1 : min hi (b + rem) ≤ b + rem := min_le_right _ _
      have hge1 : a - rem ≤ max lo (a - rem) := le_max_right _ _
      omega
    fin_cases s
    · dsimp only [mkInt]
      have hc := hclip y0 y1 (uy0 u) (uy1 u) (2 * d + 1 - sidePerpDist u 0)
        hy0u huy01 huy1 hy1L huylen (Nat.sub_le _ _)
      exact ⟨by omega, hc.1, hc.2.1, hc.2.2⟩
    · dsimp only [mkInt]
      have hc := hclip y0 y1 (uy0 u) (uy1 u) (2 * d + 1 - sidePerpDist u 1)
        hy0u huy01 huy1 hy1L huylen (Nat.sub_le _ _)
      exact ⟨hx1L, hc.1, hc.2.1, hc.2.2⟩
    · dsimp only [mkInt]
      have hc := hclip x0 x1 (ux0 u) (ux1 u) (2 * d + 1 - sidePerpDist u 2)
        hx0u hux01 hux1 hx1L huxlen (Nat.sub_le _ _)
      exact ⟨by omega, hc.1, hc.2.1, hc.2.2⟩
    · dsimp only [mkInt]
      have hc := hclip x0 x1 (ux0 u) (ux1 u) (2 * d + 1 - sidePerpDist u 3)
        hx0u hux01 hux1 hx1L huxlen (Nat.sub_le _ _)
      exact ⟨hy1L, hc.1, hc.2.1, hc.2.2⟩

end
end Paper.ReviewSlide
