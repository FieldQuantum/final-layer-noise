import Paper.ReviewS8squareCyclicLayers
import Paper.ReviewSlideWitness

/-!
# Witness boxes and reverse histories in the scheduled circuit
-/

set_option autoImplicit false
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

private lemma sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.ofList (s.toList.map f)).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- **Concrete Backward `MarkedHistories Z_* mass`:** -/
theorem concrete_backward_paths {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) {L d K r0 r1 c0 c1 : ℕ}
    (hd : 16 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1)
    (hk_le : A_cells.card ≤ d)
    (hb_half : 2 * (A_cells ∩ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
      A_cells.card)
    (hempty : A_cells.card ≤ 2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells).card)
    (U_pts : Labels)
    (hU_sub : U_pts ⊆ (A_cells.biUnion (ReviewSlide.cellSites L d K)).image siteToPoint) :
    let V := ReviewSlide.physRect L d K r0 r1 c0 c1
    let V_pts := V.image siteToPoint
    let A_star := A_cells.biUnion (ReviewSlide.cellSites L d K)
    let P_star := Pstar V A_star d
    let t₀ := d / 2
    let bwdHi := (forwardLayersPts σ V P_star d t₀ (d - t₀)).reverse
    let bwdLo := (forwardLayersPts σ V P_star d 0 t₀).reverse
    let Z_star := ∑ R ∈ V_pts.powerset, flowList V_pts bwdHi (seedPts V_pts U_pts) R
    let Perm : Finset Labels := V_pts.powerset.filter fun S =>
      ∀ u ∈ A_cells \ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1),
        ∃ x ∈ ReviewSlide.cellSites L d K u, ∃ y ∈ S, ptDist (siteToPoint x) y ≤ d
    let mass := ∑ R ∈ Perm, flowList V_pts (bwdHi ++ bwdLo) (seedPts V_pts U_pts) R
    ∃ p : MarkedHistories Z_star mass, p.d = d ∧ p.k = A_cells.card ∧ p.n = d / 8 := by
  intro V V_pts A_star P_star t₀ bwdHi bwdLo Z_star Perm mass
  let M := count L d K * K
  let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
  let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := ReviewSlide.cell_width_bounds (by omega) hK hN
  have hx_len : 20 * d ≤ x1 - x0 + 1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x0, x1]; omega
  have hy_len : 20 * d ≤ y1 - y0 + 1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hx01 : x0 ≤ x1 := by omega
  have hy01 : y0 ≤ y1 := by omega
  have hV_box : V = boxSites L x0 x1 y0 y1 := ReviewSlide.physRect_eq_boxSites (by omega) hK hN
  have hA_sub_V : A_star ⊆ V := by
    dsimp only [V, A_star]; rw [physRect_eq_biUnion_cells (by omega) hK hN]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hA_sub
  have hir := innerRect_props (by omega : 1 ≤ d) hx_len hy_len hxL hyL
  let V_circ := (innerRect L x0 x1 y0 y1 d).image siteToPoint
  have hVc_eq : V_circ = Icc (innerX0 x0 d) (innerX1 L x1 d) ×ˢ Icc (innerY0 y0 d) (innerY1 L y1 d) :=
    boxSites_image_eq hir.2.2.1 hir.2.2.2.1
  have hVc_rect : rectangle V_circ := by
    rw [hVc_eq]; intro a ha b hb z h1 h2 h3 h4
    simp only [mem_product, mem_Icc] at ha hb ⊢; omega
  have hVc_closed : crossClosed V_circ := by
    rw [hVc_eq]; intro x hx y hy
    simp only [mem_product, mem_Icc] at hx hy ⊢; exact ⟨hx.1, hy.2⟩
  have hrev_layer_in_V : ∀ ℓ, ∀ e ∈ (layerEdgesPts σ V P_star d ℓ).reverse, e.1 ∈ V_pts ∧ e.2 ∈ V_pts := by
    intro ℓ e he
    rw [List.mem_reverse] at he
    rcases List.mem_filterMap.mp he with ⟨ep, _, hsome⟩
    split_ifs at hsome with hG
    injection hsome with hEq; subst hEq
    exact ⟨mem_image_of_mem _ hG.1, mem_image_of_mem _ hG.2.1⟩
  have hrev_layer_matching : ∀ ℓ,
      (∀ e ∈ (layerEdgesPts σ V P_star d ℓ).reverse, ptDist e.1 e.2 = 1) ∧
      (layerEdgesPts σ V P_star d ℓ).reverse.Pairwise
        (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := fun ℓ => by
    have hm := layerEdgesPts_matching σ V P_star d ℓ
    refine ⟨fun e he => hm.1 e (List.mem_reverse.mp he), ?_⟩
    rw [List.pairwise_reverse]
    exact List.Pairwise.imp (fun h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hm.2
  let n := d / 8
  have h4n_le_t0 : 4 * n ≤ t₀ := by dsimp only [n, t₀]; omega
  let bwdGap := (forwardLayersPts σ V P_star d (4 * n) (t₀ - 4 * n)).reverse
  let bwdMain := (forwardLayersPts σ V P_star d 0 (4 * n)).reverse
  have hbwdLo_eq : bwdLo = bwdGap ++ bwdMain := by
    dsimp only [bwdLo, bwdGap, bwdMain]
    rw [← List.reverse_append]
    congr 1
    conv_lhs => rw [show t₀ = 4 * n + (t₀ - 4 * n) by omega, forwardLayersPts_add, Nat.zero_add]
  let bwdGroup (j : ℕ) : List Edge :=
    (layerEdgesPts σ V P_star d (4 * (n - 1 - j) + 3)).reverse ++
    (layerEdgesPts σ V P_star d (4 * (n - 1 - j) + 2)).reverse ++
    (layerEdgesPts σ V P_star d (4 * (n - 1 - j) + 1)).reverse ++
    (layerEdgesPts σ V P_star d (4 * (n - 1 - j))).reverse
  have hbwdGroup_eq : ∀ j, bwdGroup j = (forwardLayersPts σ V P_star d (4 * (n - 1 - j)) 4).reverse := by
    intro j; unfold bwdGroup forwardLayersPts
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append, Nat.add_zero]
    simp only [List.append_assoc]
  have hmain_flat : (List.range n).flatMap bwdGroup = bwdMain := by
    suffices ∀ m ≤ n, (List.range m).flatMap bwdGroup =
        (forwardLayersPts σ V P_star d (4 * (n - m)) (4 * m)).reverse by
      simpa using this n le_rfl
    intro m
    induction m with
    | zero => intro _; simp [forwardLayersPts]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ih (Nat.le_of_succ_le hm), hbwdGroup_eq m, ← List.reverse_append]
      congr 1
      have hstep : 4 * (n - (m + 1)) + 4 = 4 * (n - m) := by omega
      have hmul : 4 * (m + 1) = 4 + 4 * m := by ring
      have hidx : n - 1 - m = n - (m + 1) := by omega
      rw [hidx, hmul, forwardLayersPts_add, hstep]
  have hbwdGroup_in : ∀ j, ∀ e ∈ bwdGroup j, e.1 ∈ V_pts ∧ e.2 ∈ V_pts := fun j e he => by
    simp only [bwdGroup, List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact hrev_layer_in_V _ e h
    · exact hrev_layer_in_V _ e h
    · exact hrev_layer_in_V _ e h
    · exact hrev_layer_in_V _ e h
  have hbwdGroup_spread : ∀ j w S gb,
      gb ∈ runGroupPrefix (bwdGroup j) (bwdGroup j).length [⟨w, S, fun _ => S⟩] →
      ∀ y ∈ gb.cur, ∃ x ∈ S, ptDist x y ≤ 4 := fun j w S gb hgb =>
    four_matching_group_spread _ _ _ _
      (hrev_layer_matching _) (hrev_layer_matching _) (hrev_layer_matching _) (hrev_layer_matching _)
      S w gb hgb
  -- Cover lemma: every internal edge `p ∈ gridNNEdges V_circ` appears in `bwdGroup j`!
  have hbwdGroup_cover : ∀ j (p : Edge), p ∈ gridNNEdges V_circ →
      ∃ t < (bwdGroup j).length, listEdgeFn (bwdGroup j) t = p := by
    intro j p hp
    have he1 := gridNNEdges_mem_left hp
    have he2 := gridNNEdges_mem_right hp
    rcases mem_image.mp he1 with ⟨x, hxI, hx_eq⟩
    rcases mem_image.mp he2 with ⟨y, hyI, hy_eq⟩
    have hside : strictSide (siteToPoint x) (siteToPoint y) := by
      rw [hx_eq, hy_eq, strictSide_iff]
      rcases (mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Or.inl h1, h2⟩
      · right; exact ⟨h1, Or.inl h2⟩
    have hdist : gridDist x y = 1 := (gridDist_eq_one_iff_strictSide x y).mpr hside
    obtain ⟨r, hr_m⟩ := internal_edge hσ (4 * (n - 1 - j)) hdist
    -- Since both `matchingEdges` and `gridNNEdges` orient edges in increasing coordinate order,
    -- only `(x, y)` can appear!
    have hxy_m : (x, y) ∈ matchingEdges L (σ (4 * (n - 1 - j) + r.1)) := by
      rcases hr_m with h1 | h2
      · exact h1
      · exfalso
        have hp_inc := (mem_filter.mp hp).2
        rw [← hx_eq, ← hy_eq] at hp_inc
        have hme_inc : y.1.1 + 1 = x.1.1 ∧ y.2.1 = x.2.1 ∨ y.1.1 = x.1.1 ∧ y.2.1 + 1 = x.2.1 := by
          unfold matchingEdges at h2
          split at h2
          · have h := mem_horizMatching.mp h2; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_horizMatching.mp h2; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_vertMatching.mp h2; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
          · have h := mem_vertMatching.mp h2; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
        dsimp only [siteToPoint] at hp_inc
        rcases hp_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hme_inc with ⟨c, e⟩ | ⟨c, e⟩ <;> omega
    have hG_xy : inTerminalG V P_star d (4 * (n - 1 - j) + r.1) (x, y) := by
      have hG := innerRect_edges_in_G (by omega : 1 ≤ d) hx01 hy01 hxL hyL hx_len hy_len A_star
        (e := (x, y)) (t := 4 * (n - 1 - j) + r.1) hxI hyI
      rwa [← hV_box] at hG
    have hp_in_layer : p ∈ layerEdgesPts σ V P_star d (4 * (n - 1 - j) + r.1) :=
      List.mem_filterMap.mpr ⟨(x, y), hxy_m, by rw [if_pos hG_xy, hx_eq, hy_eq]⟩
    have hp_in_grp : p ∈ bwdGroup j := by
      fin_cases r <;> simp only [bwdGroup, List.mem_append, List.mem_reverse]
      · right; simpa using hp_in_layer
      · left; right; simpa using hp_in_layer
      · left; left; right; simpa using hp_in_layer
      · left; left; left; simpa using hp_in_layer
    obtain ⟨idx, hidx⟩ := List.get_of_mem hp_in_grp
    exact ⟨idx.1, idx.2, by dsimp only [listEdgeFn]; rw [dif_pos idx.2]; exact hidx⟩
  -- Intermediate distribution `a_mid` after `bwdHi ++ bwdGap`:
  let a_mid := flowList V_pts (bwdHi ++ bwdGap) (seedPts V_pts U_pts)
  have ha_mid_nn : ∀ S ∈ V_pts.powerset, 0 ≤ a_mid S :=
    flowList_nonneg _ (fun S _ => seedPts_nonneg V_pts U_pts S)
  have ha_mid_sum : ∑ S ∈ V_pts.powerset, a_mid S ≤ Z_star := by
    dsimp only [a_mid, Z_star]
    rw [flowList_append]
    refine flowList_mass_le bwdGap ?_ (flowList_nonneg _ (fun S _ => seedPts_nonneg V_pts U_pts S))
    intro e he
    rw [List.mem_reverse] at he
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    exact hrev_layer_in_V _ e (List.mem_reverse.mpr hek)
  have ha_mid_supp : ∀ S ∈ V_pts.powerset, 0 < a_mid S →
      ∀ y ∈ S, ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ d - 4 * n := by
    have hpre_eq : bwdHi ++ bwdGap = (forwardLayersPts σ V P_star d (4 * n) (d - 4 * n)).reverse := by
      dsimp only [bwdHi, bwdGap]
      rw [← List.reverse_append, show d - 4 * n = (t₀ - 4 * n) + (d - t₀) by omega,
        forwardLayersPts_add, show 4 * n + (t₀ - 4 * n) = t₀ by omega]
    suffices ∀ m ≤ d, ∀ S ∈ V_pts.powerset,
        0 < flowList V_pts (forwardLayersPts σ V P_star d (d - m) m).reverse (seedPts V_pts U_pts) S →
        ∀ y ∈ S, ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ m by
      intro S hS hpos
      rw [show a_mid = flowList V_pts (forwardLayersPts σ V P_star d (4 * n) (d - 4 * n)).reverse
        (seedPts V_pts U_pts) by dsimp only [a_mid]; rw [hpre_eq]] at hpos
      have hres := this (d - 4 * n) (Nat.sub_le d _) S hS
      rw [show d - (d - 4 * n) = 4 * n by omega] at hres
      exact hres hpos
    intro m
    induction m with
    | zero =>
      intro _ S _ hpos y hy
      simp only [forwardLayersPts, List.range_zero, List.flatMap_nil, List.reverse_nil, flowList] at hpos
      have hSU : S ⊆ U_pts := Classical.byContradiction fun hn => by
        rw [seedPts, if_neg hn] at hpos; exact lt_irrefl _ hpos
      exact ⟨y, hU_sub (hSU hy), by unfold ptDist natDist; omega⟩
    | succ m ih =>
      intro hm S hS hpos
      have hsplit : (forwardLayersPts σ V P_star d (d - (m + 1)) (m + 1)).reverse =
          (forwardLayersPts σ V P_star d (d - m) m).reverse ++
          (layerEdgesPts σ V P_star d (d - (m + 1))).reverse := by
        rw [← List.reverse_append]
        congr 1
        have hadd := forwardLayersPts_add σ V P_star d (d - (m + 1)) 1 m
        rw [show 1 + m = m + 1 by ring, show d - (m + 1) + 1 = d - m by omega] at hadd
        rw [hadd]; congr 1; unfold forwardLayersPts; simp [List.range_succ]
      rw [hsplit, flowList_append] at hpos
      have hM_in := hrev_layer_in_V (d - (m + 1))
      have hM_m := hrev_layer_matching (d - (m + 1))
      obtain ⟨S_prev, _, hSp_dist, hstep_sp⟩ :=
        flowList_matching_support _ hM_in hM_m.1 hM_m.2
          (flowList_nonneg _ (fun R _ => seedPts_nonneg V_pts U_pts R))
          (ih (Nat.le_of_succ_le hm)) hS hpos
      intro y hy
      obtain ⟨x, hxSp, hxy⟩ := hstep_sp y hy
      obtain ⟨a, haA, hax⟩ := hSp_dist x hxSp
      exact ⟨a, haA, (ptDist_triangle a x y).trans (by omega)⟩
  -- Run `runMultiPrefix bwdGroup n` on `suppSet`!
  let suppSet : Finset Labels :=
    V_pts.powerset.filter fun S => ∀ y ∈ S, ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ d - 4 * n
  let initMulti : List MultiBranch := suppSet.toList.map fun S => ⟨a_mid S, S, fun _ _ => ∅⟩
  have hinitMulti_w : ∀ b ∈ initMulti, 0 ≤ b.w := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact ha_mid_nn S (filter_subset _ _ (Finset.mem_toList.mp hS))
  have hinitMulti_sub : ∀ b ∈ initMulti, b.cur ⊆ V_pts := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact mem_powerset.mp (filter_subset _ _ (Finset.mem_toList.mp hS))
  have hinitMulti_dist : ∀ b ∈ initMulti, ∀ y ∈ b.cur,
      ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ d - 4 * n := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact (mem_filter.mp (Finset.mem_toList.mp hS)).2
  have hinitMulti_sum : (initMulti.map (·.w)).sum ≤ Z_star := by
    dsimp only [initMulti]; rw [List.map_map]
    change (suppSet.toList.map a_mid).sum ≤ Z_star
    rw [sum_map_toList]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hS _ => ha_mid_nn S hS)).trans ha_mid_sum
  obtain ⟨hout_w, hout_sum, hout_inv, hout_eval⟩ :=
    runMultiPrefix_props bwdGroup hbwdGroup_in hbwdGroup_spread n initMulti
      hinitMulti_w hinitMulti_sub (A_star.image siteToPoint) (d - 4 * n) hinitMulti_dist
  -- Filter to branches ending in `Perm`:
  let out := runMultiPrefix bwdGroup n initMulti
  let good := out.filter fun b => decide (b.cur ∈ Perm)
  have hgood_mem : ∀ b ∈ good, b ∈ out ∧ b.cur ∈ Perm := fun b hb => by
    have ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact ⟨h1, of_decide_eq_true h2⟩
  -- For every `b ∈ good` and every `j : Fin n`, build `MarkedCycle d A_cells.card`!
  have hbuild_sweep : ∀ (b : MultiBranch), b ∈ good → ∀ j : Fin n,
      ∃ sw : MarkedCycle d A_cells.card,
        updates sw = (active (bwdGroup j.1).length (listEdgeFn (bwdGroup j.1)) (b.states j.1)).card := by
    intro b hb j
    have ⟨hb_out, hb_perm⟩ := hgood_mem b hb
    obtain ⟨hfol, hsub_j, hdist_j, hback_j⟩ := (hout_inv b hb_out).2.2 j.1 j.2
    -- 1. White witness boxes: every empty cell center has `ptDist > d` from `A_star`!
    have hwhite_j : ∀ u ∈ (Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells, ReviewSlide.cellCenter L d K u ∉ b.states j.1 0 := by
      intro u hu hmem
      obtain ⟨a_pt, ha_im, had⟩ := hdist_j (ReviewSlide.cellCenter L d K u) hmem
      rcases mem_image.mp ha_im with ⟨a, ha_star, rfl⟩
      rcases mem_biUnion.mp ha_star with ⟨u', hu'A, hau'⟩
      have hcell_eq : siteCell L d K a = u' := (mem_filter.mp hau').2
      have hne : siteCell L d K a ≠ u := by
        rw [hcell_eq]; intro heq; exact (mem_sdiff.mp hu).2 (heq ▸ hu'A)
      have hgt := ReviewSlide.cellCenter_dist_gt_d (by omega : 1 ≤ d) hK hN hne
      have hdist_le : ptDist (siteToPoint a) (ReviewSlide.cellCenter L d K u) ≤ d := by
        have hle_d : d - 4 * n + 4 * j.1 ≤ d := by omega
        exact had.trans hle_d
      rw [ptDist_symm] at hdist_le
      unfold ptDist siteToPoint at hdist_le
      dsimp only at hdist_le
      omega
    obtain ⟨wb⟩ := ReviewSlide.white_witness_boxes (by omega : 1 ≤ d) hK hN hr hc hrM hcM A_cells hempty
      (b.states j.1 0) hwhite_j
    -- 2. Black witness boxes: every non-artificial occupied cell has a black site in `b.states j 0` within `2 * d`!
    have hblack_j : ∀ u ∈ A_cells \ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1),
        ∃ x ∈ ReviewSlide.cellSites L d K u, ∃ w : Site L, siteToPoint w ∈ b.states j.1 0 ∧ gridDist x w ≤ 2 * d := by
      intro u hu
      obtain ⟨x, hx_cell, y, hy_cur, hxy_le⟩ := (mem_filter.mp hb_perm).2 u hu
      obtain ⟨w_pt, hw_mem, hwy_le⟩ := hback_j y hy_cur
      rcases mem_image.mp (hsub_j hw_mem) with ⟨w, _, rfl⟩
      refine ⟨x, hx_cell, w, hw_mem, ?_⟩
      rw [← ptDist_siteToPoint]
      have htri := ptDist_triangle (siteToPoint x) y (siteToPoint w)
      rw [ptDist_symm y (siteToPoint w)] at htri
      have h4nj : 4 * (n - j.1) ≤ d := by dsimp only [n]; omega
      omega
    obtain ⟨bb⟩ := ReviewSlide.black_witness_boxes (by omega : 1 ≤ d) hK hN hr hc hrM hcM A_cells hA_sub hb_half
      (b.states j.1 0) hblack_j
    -- 3. Assemble `MarkedCycle d A_cells.card`!
    have hsw_sweep : Sweep (gridNNEdges V_circ) (bwdGroup j.1).length (listEdgeFn (bwdGroup j.1)) (b.states j.1) := by
      refine ⟨hbwdGroup_cover j.1, gridNNEdges_degree_le_four V_circ, fun t ht x hx => ?_⟩
      have hf := hfol t ht x hx
      exact ⟨mem_filter.mpr ⟨mem_range.mpr ht, hf.1⟩, hf.2⟩
    refine ⟨{
      V := V_circ
      E := gridNNEdges V_circ
      g := (bwdGroup j.1).length
      edge := listEdgeFn (bwdGroup j.1)
      state := b.states j.1
      rect := hVc_rect
      closed := hVc_closed
      all := gridNNEdges_allSides V_circ
      sweep := hsw_sweep
      copies := groups_copy bwdGroup n initMulti b hb_out j.1 j.2
      black := bb
      white := wb
    }, rfl⟩
  -- Choose `pathFun a j` for `a : Fin good.length`, `j : Fin n`!
  let pathFun (a : Fin good.length) (j : Fin n) : MarkedCycle d A_cells.card :=
    (hbuild_sweep (good.get a) (List.get_mem good a) j).choose
  have hpath_upd : ∀ a j, updates (pathFun a j) =
      (active (bwdGroup j.1).length (listEdgeFn (bwdGroup j.1)) ((good.get a).states j.1)).card :=
    fun a j => (hbuild_sweep (good.get a) (List.get_mem good a) j).choose_spec
  -- Check `∑ a : Fin good.length, (good.get a).w ≤ Z_star`!
  have hfin_sum : ∀ {α : Type} (L : List α) (f : α → ℝ),
      ∑ a : Fin L.length, f (L.get a) = (L.map f).sum := by
    intro α L f
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
        List.get_cons_zero, List.get_cons_succ]
      congr 1
  have hfilter_sum_le : ∀ {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ),
      (∀ x ∈ L, 0 ≤ f x) → ((L.filter p).map f).sum ≤ (L.map f).sum := by
    intro α L p f hnn
    induction L with
    | nil => simp
    | cons x xs ih =>
      have h1 := ih (fun y hy => hnn y (List.mem_cons_of_mem x hy))
      have hx := hnn x List.mem_cons_self
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith
  have hfilter_sum_ite : ∀ {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ),
      ((L.filter p).map f).sum = (L.map fun x => if p x then f x else 0).sum := by
    intro α L p f
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x
      · simp [ih]
      · simp [ih]
  have hnorm : ∑ a : Fin good.length, (good.get a).w ≤ Z_star := by
    rw [hfin_sum good (fun b => b.w)]
    exact (hfilter_sum_le out _ (fun b => b.w) hout_w).trans (hout_sum.le.trans hinitMulti_sum)
  -- Check `mass ≤ ∑ a, (good.get a).w * (4 / 5) ^ (∑ j, updates (pathFun a j))`!
  have hbranch : mass ≤
      ∑ a : Fin good.length, (good.get a).w * (4 / 5 : ℝ) ^ (∑ j : Fin n, updates (pathFun a j)) := by
    have heq_rhs : (∑ a : Fin good.length, (good.get a).w *
        (4 / 5 : ℝ) ^ (∑ j : Fin n, updates (pathFun a j))) =
        (out.map fun b => b.w * (4 / 5 : ℝ) ^
          (∑ j ∈ range n, (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) (b.states j)).card) *
          (if b.cur ∈ Perm then (1 : ℝ) else 0)).sum := by
      have h1 : (∑ a : Fin good.length, (good.get a).w *
          (4 / 5 : ℝ) ^ (∑ j : Fin n, updates (pathFun a j))) =
          ∑ a : Fin good.length, (good.get a).w * (4 / 5 : ℝ) ^
            (∑ j ∈ range n, (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) ((good.get a).states j)).card) := by
        refine sum_congr rfl fun a _ => ?_
        congr 2
        simp_rw [hpath_upd a]
        rw [Fin.sum_univ_eq_sum_range (fun j => (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) ((good.get a).states j)).card) n]
      rw [h1, hfin_sum good (fun b => b.w * (4 / 5 : ℝ) ^
          (∑ j ∈ range n, (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) (b.states j)).card)),
        hfilter_sum_ite out (fun b => decide (b.cur ∈ Perm))]
      congr 1; apply List.map_congr_left; intro b _
      by_cases hP : b.cur ∈ Perm <;> simp [hP]
    rw [heq_rhs, hout_eval (fun R => if R ∈ Perm then (1 : ℝ) else 0), hmain_flat]
    dsimp only [initMulti]
    rw [List.map_map]
    change (suppSet.toList.map fun S => a_mid S * evalList bwdMain (fun R => if R ∈ Perm then 1 else 0) S).sum ≥ _
    rw [sum_map_toList]
    have hsum2 : ∑ S ∈ suppSet, a_mid S * evalList bwdMain (fun R => if R ∈ Perm then 1 else 0) S =
        ∑ S ∈ V_pts.powerset, a_mid S * evalList bwdMain (fun R => if R ∈ Perm then 1 else 0) S := by
      refine Finset.sum_subset (filter_subset _ _) fun S hS hnot => ?_
      have ha0 : a_mid S = 0 := Classical.byContradiction fun hne => by
        have hpos : 0 < a_mid S := lt_of_le_of_ne (ha_mid_nn S hS) (Ne.symm hne)
        exact hnot (mem_filter.mpr ⟨hS, ha_mid_supp S hS hpos⟩)
      rw [ha0, zero_mul]
    rw [hsum2]
    have hbwdMain_in : ∀ e ∈ bwdMain, e.1 ∈ V_pts ∧ e.2 ∈ V_pts := fun e he => by
      rw [← hmain_flat] at he
      rcases List.mem_flatMap.mp he with ⟨j, _, hej⟩
      exact hbwdGroup_in j e hej
    rw [← flowList_adjoint bwdMain hbwdMain_in]
    have hmass_eq : ∑ T ∈ V_pts.powerset, flowList V_pts bwdMain a_mid T * (if T ∈ Perm then 1 else 0) = mass := by
      dsimp only [mass, a_mid]
      rw [← flowList_append, List.append_assoc, ← hbwdLo_eq]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
      rw [Finset.inter_eq_right.mpr (filter_subset _ _)]
    rw [hmass_eq]
  exact ⟨{
    d := d
    k := A_cells.card
    n := n
    size := hk_le
    count := good.length
    path := pathFun
    w := fun a => (good.get a).w
    pos := fun a => hout_w (good.get a) (hgood_mem _ (List.get_mem good a)).1
    norm := hnorm
    branch := hbranch
  }, rfl, rfl, rfl⟩


end
end Paper.ReviewS8squareCyclic
