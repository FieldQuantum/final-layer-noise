import Paper.ReviewSlideRect
import Paper.ReviewSlideMarked

/-!
# Two families of marked boxes in a variable-width tiling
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

private lemma nat_tri_3d {p w x d : ℕ} (h1 : p ≤ w + d) (h2 : w - d ≤ p)
    (h3 : (x - w) + (w - x) ≤ 2 * d) : p ≤ x + 3 * d ∧ x ≤ p + 3 * d := by omega

private lemma sep_disj_aux {p x1 x2 b1 a2 d : ℕ}
    (hp1 : p ≤ x1 + 3 * d) (hx1 : x1 ≤ b1 - 1) (hp2 : x2 ≤ p + 3 * d) (hx2 : a2 ≤ x2)
    (hgap : b1 + 20 * d ≤ a2) (hd : 1 ≤ d) : False := by omega

/-- **Concrete Type 1 (Black) Witness Boxes `WitnessBoxes V_circ S_t d k True`:**
Given a cell rectangle `V_cells = Icc r0 r1 ×ˢ Icc c0 c1`, occupied cells `A_cells ⊆ V_cells`
with `k = A_cells.card`, `b = (A_cells ∩ artificialCells M V_cells).card`, `2 * b ≤ k`,
and a swap coloring `S_t : Labels` such that every non-artificial occupied cell `u ∈ A_cells \ artificialCells`
has a black site `w_u ∈ S_t` within physical `gridDist ≤ 2 * d` of `cellSites L d K u`:
taking the largest mod-2 residue class of `u` yields `WitnessBoxes V_circ S_t d k True` -/
theorem black_witness_boxes {L d K r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1)
    (hb_half : 2 * (A_cells ∩ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
      A_cells.card)
    (S_t : Labels)
    (hwit : ∀ u ∈ A_cells \ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1),
      ∃ x ∈ cellSites L d K u, ∃ w : Site L, siteToPoint w ∈ S_t ∧ gridDist x w ≤ 2 * d) :
    let M := count L d K * K
    let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
    let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
    let V_circ := (innerRect L x0 x1 y0 y1 d).image siteToPoint
    Nonempty (WitnessBoxes V_circ S_t d A_cells.card True) := by
  set M := count L d K * K
  set x0 := axisStart L M r0
  set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0
  set y1 := axisStart L M (c1 + 1) - 1
  set ix0 := innerX0 x0 d
  set ix1 := innerX1 L x1 d
  set iy0 := innerY0 y0 d
  set iy1 := innerY1 L y1 d
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hx_len : 20 * d ≤ x1 - x0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x0, x1]; omega
  have hy_len : 20 * d ≤ y1 - y0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hir := innerRect_props hd hx_len hy_len hxL hyL
  have hix_len : 2 * d + 1 ≤ ix1 - ix0 + 1 := by omega
  have hiy_len : 2 * d + 1 ≤ iy1 - iy0 + 1 := by omega
  have hVc_eq : (innerRect L x0 x1 y0 y1 d).image siteToPoint = Icc ix0 ix1 ×ˢ Icc iy0 iy1 :=
    boxSites_image_eq hir.2.2.1 hir.2.2.2.1
  -- Non-artificial occupied cells `Int_occ := A_cells \ artificialCells`:
  let Int_occ := A_cells \ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)
  have hInt_card : A_cells.card ≤ 2 * Int_occ.card := by
    have hsplit : Int_occ.card + (A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)).card = A_cells.card :=
      card_sdiff_add_card_inter _ _
    omega
  -- Choose a 2-separated subset `T ⊆ Int_occ` with `Int_occ.card ≤ 4 * T.card` via `FinalLayer.choose_residue`!
  obtain ⟨T, hT_sub, hT_sep, hT_card⟩ := choose_residue Int_occ 2 (by norm_num)
  -- For each `u ∈ T`, pick its black witness `w(u) : Point` (from `hwit`)!
  let pickW (u : Point) : Point :=
    if hu : u ∈ Int_occ then siteToPoint (hwit u hu).choose_spec.2.choose else (0, 0)
  have hpickW_spec : ∀ (u : Point) (hu : u ∈ Int_occ), ∃ x ∈ cellSites L d K u,
      pickW u ∈ S_t ∧ gridDist x (hwit u hu).choose_spec.2.choose ≤ 2 * d ∧
      pickW u = siteToPoint (hwit u hu).choose_spec.2.choose := fun u hu => by
    refine ⟨(hwit u hu).choose, (hwit u hu).choose_spec.1, ?_, (hwit u hu).choose_spec.2.choose_spec.2, ?_⟩
    · simp only [pickW, hu, ↓reduceDIte]; exact (hwit u hu).choose_spec.2.choose_spec.1
    · simp only [pickW, hu, ↓reduceDIte]
  -- Every non-artificial cell `u ∈ Int_occ` has `u.1 > r0` (whenever `0 < x0`), etc., so its sites are at
  -- distance `≥ 20 * d` from every artificial side of `V`, hence `pickW u ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1`!
  have hpickW_in_Vc : ∀ u ∈ Int_occ, pickW u ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1 := by
    intro u hu
    have hu_in_A : u ∈ A_cells := (mem_sdiff.mp hu).1
    have hu_not_art : u ∉ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1) := (mem_sdiff.mp hu).2
    have hu_rect := mem_product.mp (hA_sub hu_in_A)
    have hu1 := mem_Icc.mp hu_rect.1; have hu2 := mem_Icc.mp hu_rect.2
    obtain ⟨x, hx_cell, _, hdist_xw, hpw_eq⟩ := hpickW_spec u hu
    set w := (hwit u hu).choose_spec.2.choose
    rw [cellSites_eq_boxSites hd hK hN u] at hx_cell
    have hx' := (mem_filter.mp hx_cell).2
    rw [gridDist_eq_natDist] at hdist_xw; unfold natDist at hdist_xw
    have hpw1 : (pickW u).1 = w.1.1 := congrArg Prod.fst hpw_eq
    have hpw2 : (pickW u).2 = w.2.1 := congrArg Prod.snd hpw_eq
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · -- `ix0 ≤ (pickW u).1`
      dsimp only [ix0, innerX0]
      split_ifs with h0
      · have hr0_pos : 0 < r0 := Classical.byContradiction fun h => by
          have hr0 : r0 = 0 := by omega
          have hx0_zero : x0 = 0 := by dsimp only [x0]; rw [hr0, axisStart_zero]
          omega
        have hu_gt : r0 < u.1 := Classical.byContradiction fun hle => by
          have heq : u.1 = r0 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (r0 - 1, u.2),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, by simp [mem_product, mem_Icc]; omega⟩, ?_⟩
          rw [strictSide_iff]; left; exact ⟨Or.inr (by omega), rfl⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ u.1 by omega)
        have h1 : 1 * (L / M) ≤ (u.1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [x0, M] at hx' hgap h1 hwb ⊢; omega
      · omega
    · -- `(pickW u).1 ≤ ix1`
      dsimp only [ix1, innerX1]
      split_ifs with h1
      · have hr1_lt : r1 + 1 < M := Classical.byContradiction fun hge => by
          have hr1 : r1 + 1 = M := by omega
          have hL : axisStart L M (r1 + 1) = L := by rw [hr1, axisStart_end hM]
          dsimp only [x1] at h1; omega
        have hu_lt : u.1 < r1 := Classical.byContradiction fun hge => by
          have heq : u.1 = r1 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (r1 + 1, u.2),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨hr1_lt, by omega⟩, by simp [mem_product, mem_Icc]⟩, ?_⟩
          rw [strictSide_iff]; left; exact ⟨Or.inl (by omega), rfl⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
        have h1' : 1 * (L / M) ≤ (r1 + 1 - (u.1 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hpos : 1 ≤ axisStart L M (u.1 + 1) := by rw [axisStart_step]; omega
        dsimp only [x1, M] at hx' hgap h1' hpos hwb ⊢; omega
      · have hw_lt : w.1.1 < L := w.1.2
        dsimp only [x1] at h1 ⊢; omega
    · -- `iy0 ≤ (pickW u).2`
      dsimp only [iy0, innerY0]
      split_ifs with h0
      · have hc0_pos : 0 < c0 := Classical.byContradiction fun h => by
          have hc0 : c0 = 0 := by omega
          have hy0_zero : y0 = 0 := by dsimp only [y0]; rw [hc0, axisStart_zero]
          omega
        have hu_gt : c0 < u.2 := Classical.byContradiction fun hle => by
          have heq : u.2 = c0 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (u.1, c0 - 1),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, by simp [mem_product, mem_Icc]; omega⟩, ?_⟩
          rw [strictSide_iff]; right; exact ⟨rfl, Or.inr (by omega)⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ u.2 by omega)
        have h1 : 1 * (L / M) ≤ (u.2 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [y0, M] at hx' hgap h1 hwb ⊢; omega
      · omega
    · -- `(pickW u).2 ≤ iy1`
      dsimp only [iy1, innerY1]
      split_ifs with h1
      · have hc1_lt : c1 + 1 < M := Classical.byContradiction fun hge => by
          have hc1 : c1 + 1 = M := by omega
          have hL : axisStart L M (c1 + 1) = L := by rw [hc1, axisStart_end hM]
          dsimp only [y1] at h1; omega
        have hu_lt : u.2 < c1 := Classical.byContradiction fun hge => by
          have heq : u.2 = c1 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (u.1, c1 + 1),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, hc1_lt⟩, by simp [mem_product, mem_Icc]⟩, ?_⟩
          rw [strictSide_iff]; right; exact ⟨rfl, Or.inl (by omega)⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
        have h1' : 1 * (L / M) ≤ (c1 + 1 - (u.2 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hpos : 1 ≤ axisStart L M (u.2 + 1) := by rw [axisStart_step]; omega
        dsimp only [y1, M] at hx' hgap h1' hpos hwb ⊢; omega
      · have hw_lt : w.2.1 < L := w.2.2
        dsimp only [y1] at h1 ⊢; omega
  -- Pairwise disjointness of `clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u)` for distinct `u₁, u₂ ∈ T`!
  have hboxes_disj : ∀ u₁ ∈ T, ∀ u₂ ∈ T, u₁ ≠ u₂ →
      ∀ p, p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u₁) →
           p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u₂) → False := by
    intro u₁ hu₁ u₂ hu₂ hne p hp₁ hp₂
    have hsep := hT_sep u₁ hu₁ u₂ hu₂ hne
    obtain ⟨x₁, hx₁c, _, hd₁, hpw₁⟩ := hpickW_spec u₁ (hT_sub hu₁)
    obtain ⟨x₂, hx₂c, _, hd₂, hpw₂⟩ := hpickW_spec u₂ (hT_sub hu₂)
    rw [cellSites_eq_boxSites hd hK hN u₁] at hx₁c
    rw [cellSites_eq_boxSites hd hK hN u₂] at hx₂c
    have hx₁' := (mem_filter.mp hx₁c).2
    have hx₂' := (mem_filter.mp hx₂c).2
    rw [gridDist_eq_natDist] at hd₁ hd₂; unfold natDist at hd₁ hd₂
    have hp₁' := mem_product.mp hp₁; have hp₂' := mem_product.mp hp₂
    have hp1a := mem_Icc.mp hp₁'.1; have hp1b := mem_Icc.mp hp₁'.2
    have hp2a := mem_Icc.mp hp₂'.1; have hp2b := mem_Icc.mp hp₂'.2
    have hpw1a : (pickW u₁).1 = (hwit u₁ (hT_sub hu₁)).choose_spec.2.choose.1.1 := congrArg Prod.fst hpw₁
    have hpw1b : (pickW u₁).2 = (hwit u₁ (hT_sub hu₁)).choose_spec.2.choose.2.1 := congrArg Prod.snd hpw₁
    have hpw2a : (pickW u₂).1 = (hwit u₂ (hT_sub hu₂)).choose_spec.2.choose.1.1 := congrArg Prod.fst hpw₂
    have hpw2b : (pickW u₂).2 = (hwit u₂ (hT_sub hu₂)).choose_spec.2.choose.2.1 := congrArg Prod.snd hpw₂
    have h1x := nat_tri_3d (le_trans hp1a.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp1a.1)
      (by rw [hpw1a]; exact le_trans (Nat.le_add_right _ _) hd₁)
    have h1y := nat_tri_3d (le_trans hp1b.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp1b.1)
      (by rw [hpw1b]; exact le_trans (Nat.le_add_left _ _) hd₁)
    have h2x := nat_tri_3d (le_trans hp2a.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp2a.1)
      (by rw [hpw2a]; exact le_trans (Nat.le_add_right _ _) hd₂)
    have h2y := nat_tri_3d (le_trans hp2b.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp2b.1)
      (by rw [hpw2b]; exact le_trans (Nat.le_add_left _ _) hd₂)
    have hgap2 : ∀ a b : ℕ, a + 2 ≤ b → axisStart L M (a + 1) + 20 * d ≤ axisStart L M b := by
      intro a b hab
      have hg := axisStart_gap_ge (L := L) (M := M) (show a + 1 ≤ b by omega)
      have hm : 1 * (L / M) ≤ (b - (a + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
      have hmo := axisStart_mono (L := L) (M := M) (show a + 1 ≤ b by omega)
      omega
    dsimp only [M] at hgap2
    rcases hsep with h | h | h | h
    · exact sep_disj_aux h1x.1 hx₁'.2.1 h2x.2 hx₂'.1 (hgap2 u₁.1 u₂.1 h) hd
    · exact sep_disj_aux h2x.1 hx₂'.2.1 h1x.2 hx₁'.1 (hgap2 u₂.1 u₁.1 h) hd
    · exact sep_disj_aux h1y.1 hx₁'.2.2.2 h2y.2 hx₂'.2.2.1 (hgap2 u₁.2 u₂.2 h) hd
    · exact sep_disj_aux h2y.1 hx₂'.2.2.2 h1y.2 hx₁'.2.2.1 (hgap2 u₂.2 u₁.2 h) hd
  have hpickW_inj : Set.InjOn pickW (↑T : Set Point) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact Classical.byContradiction fun hne => by
      have h1 := (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u₁ (hT_sub hu₁))).1
      have h2 : pickW u₁ ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u₂) := by
        rw [heq]; exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u₂ (hT_sub hu₂))).1
      exact hboxes_disj u₁ hu₁ u₂ hu₂ hne (pickW u₁) h1 h2
  -- Assemble `WitnessBoxes` with `indices = T.image pickW`!
  refine ⟨{
    indices := T.image pickW
    box := clippedWitnessBox ix0 ix1 iy0 iy1 d
    count := by
      rw [card_image_of_injOn hpickW_inj]
      have : 2 ^ 2 = 4 := by norm_num
      rw [this] at hT_card
      omega
    inside := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      rw [hVc_eq]
      exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).2.1
    shape := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).2.2.1
    size := fun i hi b => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).2.2.2 b
    apart := fun i hi j hj p hpi hpj => by
      rcases mem_image.mp hi with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp hj with ⟨u₂, hu₂, rfl⟩
      exact Classical.byContradiction fun hne =>
        hboxes_disj u₁ hu₁ u₂ hu₂ (fun he => hne (congrArg pickW he)) p hpi hpj
    witness := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact ⟨(clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).1,
        iff_of_true (hpickW_spec u (hT_sub hu)).choose_spec.2.1 trivial⟩
  }⟩

/-- Center physical coordinate of a coarse cell `u` -/
def cellCenter (L d K : ℕ) (u : Point) : Point :=
  let M := count L d K * K
  ((axisStart L M u.1 + axisStart L M (u.1 + 1)) / 2,
   (axisStart L M u.2 + axisStart L M (u.2 + 1)) / 2)

/-- The center `cellCenter L d K u` of any empty cell `u ∈ V_cells \ A_cells` has physical
distance `≥ 10 * d > d` from EVERY site outside `cellSites L d K u` (in particular from `A_star`) -/
theorem cellCenter_dist_gt_d {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    {u : Point} {x : Site L} (hx_not : siteCell L d K x ≠ u) :
    d < natDist (cellCenter L d K u).1 x.1.1 + natDist (cellCenter L d K u).2 x.2.1 := by
  set M := count L d K * K
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hq : 0 < L / M := by omega
  have hspec1 := axisIndex_spec hM hq x.1.2
  have hspec2 := axisIndex_spec hM hq x.2.2
  have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
  have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
  have hor : (siteCell L d K x).1 ≠ u.1 ∨ (siteCell L d K x).2 ≠ u.2 :=
    Classical.byContradiction fun h => by
      push_neg at h; exact hx_not (Prod.ext h.1 h.2)
  unfold cellCenter natDist; dsimp only
  dsimp only [M] at hspec1 hspec2 hstep1 hstep2 hwb
  rcases hor with h1 | h2
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hm := axisStart_mono (L := L) (M := M) (show (siteCell L d K x).1 + 1 ≤ u.1 by omega)
      change axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.1.1 + 1) ≤
        axisStart L (count L d K * K) u.1 at hm
      split_ifs at hstep1 <;> omega
    · have hm := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ (siteCell L d K x).1 by omega)
      change axisStart L (count L d K * K) (u.1 + 1) ≤
        axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.1.1) at hm
      split_ifs at hstep1 <;> omega
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hm := axisStart_mono (L := L) (M := M) (show (siteCell L d K x).2 + 1 ≤ u.2 by omega)
      change axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.2.1 + 1) ≤
        axisStart L (count L d K * K) u.2 at hm
      split_ifs at hstep2 <;> omega
    · have hm := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ (siteCell L d K x).2 by omega)
      change axisStart L (count L d K * K) (u.2 + 1) ≤
        axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.2.1) at hm
      split_ifs at hstep2 <;> omega

/-- **Concrete Type 2 (White) Witness Boxes `WitnessBoxes V_circ S_t d k False`:**
Given `V_cells = Icc r0 r1 ×ˢ Icc c0 c1`, `A_cells ⊆ V_cells` with at least `k / 2` empty cells
(`A_cells.card ≤ 2 * (V_cells \ A_cells).card`), and a swap coloring `S_t : Labels` such that
every empty cell center `cellCenter L d K u` is NOT in `S_t`:
the radius-`d` boxes around the empty cell centers lie strictly inside their own cells AND inside
`V_circ`, hence are automatically pairwise disjoint and yield `WitnessBoxes V_circ S_t d k False` -/
theorem white_witness_boxes {L d K r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (A_cells : Finset Point)
    (hempty : A_cells.card ≤ 2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells).card)
    (S_t : Labels)
    (hwhite : ∀ u ∈ (Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells, cellCenter L d K u ∉ S_t) :
    let M := count L d K * K
    let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
    let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
    let V_circ := (innerRect L x0 x1 y0 y1 d).image siteToPoint
    Nonempty (WitnessBoxes V_circ S_t d A_cells.card False) := by
  set M := count L d K * K
  set x0 := axisStart L M r0
  set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0
  set y1 := axisStart L M (c1 + 1) - 1
  set ix0 := innerX0 x0 d
  set ix1 := innerX1 L x1 d
  set iy0 := innerY0 y0 d
  set iy1 := innerY1 L y1 d
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hx_len : 20 * d ≤ x1 - x0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x0, x1]; omega
  have hy_len : 20 * d ≤ y1 - y0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hir := innerRect_props hd hx_len hy_len hxL hyL
  have hix_len : 2 * d + 1 ≤ ix1 - ix0 + 1 := by omega
  have hiy_len : 2 * d + 1 ≤ iy1 - iy0 + 1 := by omega
  have hVc_eq : (innerRect L x0 x1 y0 y1 d).image siteToPoint = Icc ix0 ix1 ×ˢ Icc iy0 iy1 :=
    boxSites_image_eq hir.2.2.1 hir.2.2.2.1
  let Emp := (Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells
  have hbox_in_cell : ∀ u ∈ Emp,
      clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d K u) ⊆
      Ico (axisStart L M u.1) (axisStart L M (u.1 + 1)) ×ˢ
      Ico (axisStart L M u.2) (axisStart L M (u.2 + 1)) := by
    intro u hu p hp
    have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
    have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
    have ⟨hp1, hp2⟩ := mem_product.mp hp
    have hp1' := mem_Icc.mp hp1; have hp2' := mem_Icc.mp hp2
    have hp1_lo : (cellCenter L d K u).1 - d ≤ p.1 := le_trans (le_max_right _ _) hp1'.1
    have hp1_hi : p.1 ≤ (cellCenter L d K u).1 + d := le_trans hp1'.2 (min_le_right _ _)
    have hp2_lo : (cellCenter L d K u).2 - d ≤ p.2 := le_trans (le_max_right _ _) hp2'.1
    have hp2_hi : p.2 ≤ (cellCenter L d K u).2 + d := le_trans hp2'.2 (min_le_right _ _)
    unfold cellCenter at hp1_lo hp1_hi hp2_lo hp2_hi
    dsimp only at hp1_lo hp1_hi hp2_lo hp2_hi
    dsimp only [M] at hstep1 hstep2 hwb ⊢
    split_ifs at hstep1 hstep2 <;>
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcenter_in_Vc : ∀ u ∈ Emp, cellCenter L d K u ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1 := by
    intro u hu
    have hu_rect := mem_product.mp (mem_sdiff.mp hu).1
    have hu1 := mem_Icc.mp hu_rect.1; have hu2 := mem_Icc.mp hu_rect.2
    have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
    have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
    have hm1 := axisStart_mono (L := L) (M := M) hu1.1
    have hm2 := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm3 := axisStart_mono (L := L) (M := M) hu2.1
    have hm4 := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    have hgap1 : 20 * d ≤ axisStart L M (u.1 + 1) - axisStart L M u.1 := by
      split_ifs at hstep1 <;> omega
    have hgap2 : 20 * d ≤ axisStart L M (u.2 + 1) - axisStart L M u.2 := by
      split_ifs at hstep2 <;> omega
    unfold cellCenter ix0 ix1 iy0 iy1 innerX0 innerX1 innerY0 innerY1
    dsimp only [x0, x1, y0, y1]
    dsimp only [M] at hm1 hm2 hm3 hm4 hgap1 hgap2 ⊢
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩,
      mem_Icc.mpr ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩⟩
  have hcell_boxes_disj : ∀ u₁ ∈ Emp, ∀ u₂ ∈ Emp, u₁ ≠ u₂ →
      ∀ p, p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d K u₁) →
           p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d K u₂) → False := by
    intro u₁ hu₁ u₂ hu₂ hne p hp₁ hp₂
    have h1 := mem_product.mp (hbox_in_cell u₁ hu₁ hp₁)
    have h2 := mem_product.mp (hbox_in_cell u₂ hu₂ hp₂)
    have h1a := mem_Ico.mp h1.1; have h1b := mem_Ico.mp h1.2
    have h2a := mem_Ico.mp h2.1; have h2b := mem_Ico.mp h2.2
    have hor : u₁.1 ≠ u₂.1 ∨ u₁.2 ≠ u₂.2 :=
      Classical.byContradiction fun h => by
        push_neg at h; exact hne (Prod.ext h.1 h.2)
    rcases hor with h | h
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have := axisStart_mono (L := L) (M := M) (show u₁.1 + 1 ≤ u₂.1 by omega); omega
      · have := axisStart_mono (L := L) (M := M) (show u₂.1 + 1 ≤ u₁.1 by omega); omega
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have := axisStart_mono (L := L) (M := M) (show u₁.2 + 1 ≤ u₂.2 by omega); omega
      · have := axisStart_mono (L := L) (M := M) (show u₂.2 + 1 ≤ u₁.2 by omega); omega
  have hcenter_inj : Set.InjOn (cellCenter L d K) (↑Emp : Set Point) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact Classical.byContradiction fun hne => by
      have h1 := (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u₁ hu₁)).1
      have h2 : cellCenter L d K u₁ ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d K u₂) := by
        rw [heq]; exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u₂ hu₂)).1
      exact hcell_boxes_disj u₁ hu₁ u₂ hu₂ hne _ h1 h2
  refine ⟨{
    indices := Emp.image (cellCenter L d K)
    box := clippedWitnessBox ix0 ix1 iy0 iy1 d
    count := by
      rw [card_image_of_injOn hcenter_inj]
      dsimp only [Emp]
      omega
    inside := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      rw [hVc_eq]
      exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).2.1
    shape := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).2.2.1
    size := fun i hi b => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).2.2.2 b
    apart := fun i hi j hj p hpi hpj => by
      rcases mem_image.mp hi with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp hj with ⟨u₂, hu₂, rfl⟩
      exact Classical.byContradiction fun hne =>
        hcell_boxes_disj u₁ hu₁ u₂ hu₂ (fun he => hne (congrArg (cellCenter L d K) he)) p hpi hpj
    witness := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact ⟨(clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).1,
        iff_of_false (hwhite u hu) id⟩
  }⟩


end
end Paper.ReviewSlide
