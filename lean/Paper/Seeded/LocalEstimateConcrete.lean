import Paper.Seeded.CircuitDisintegration
import Paper.Seeded.SwapScheduleConcrete

/-!
# Concrete Proposition 1 / Two-Point Estimate (SM Eq. S4) on the 2D Random Circuit

This module completes the end-to-end concrete verification of Supplementary Material Sections II–III
(Proposition 1, SM Eq. S4) on the actual depth-`d` four-matching 2D random circuit
`Paper.Seeded.Circuit.circuitBorn L d U` under `Paper.HaarMeasure.circuitHaar`:

1. **Active vs. Full `flowList` Preservation & Non-Artificial Active Sites:**
   - Proves `flowList V_act es (seedPts V_act U) = flowList V_full es (seedPts V_full U)` whenever
     `U ⊆ V_act ⊆ V_full` and every edge of `es` lies in `V_act`.
   - Proves every non-artificial cell `u ∈ V_cells \ artificialCells M V_cells` is separated by
     `> 4` graph steps from `artSides V` (hence from `Pstar V A_star d`), so every site
     `x ∈ cellSites L d u` is touched by a terminal gate of `G` (active, outside idle set `J`).
2. **Serialized Multi-Rectangle Heisenberg Gate List & Cone Spread `≤ d`:**
   - Proves the `i`-th rectangle's subsequence of the reversed terminal gate list equals
     `(forwardLayersPts (V_rect i) (P_star i) d 0 d).reverse`.
   - Proves the Heisenberg causal cone spreads by at most `d` Manhattan steps (`heisCone_dist_le_d`)
     via `SwapScheduleConcrete.cone_add` and `cone_matching_dist_one`.
3. **Concrete `StrictLayerInput` Assembly (`concrete_layer_input`):**
   - Wires `CircuitDisintegration.heisAvg`, `heisAvg_haarPass`, `heisAvg_end`,
     `measuredSquare_integrable`, `output_twirl_selected`, `LocalGeometry.idle_wires_card_le`,
     and `SwapScheduleConcrete.concrete_box_schedule` into `FixedInterfaces.StrictLayerInput`.
4. **Concrete `cellTests`, `StrictLayerEndpoint`, `StrictLayerPattern`, and `StrictLayerBoxes`:**
   - Proves exact cell-test restriction identities splitting `U = U_in ⊔ U_out`, constructing
     `StrictLayerEndpoint.unconditioned` (`r = 0`) and `StrictLayerEndpoint.records` (`r > 0`)
     using `CircuitDisintegration.terminal_disintegration` + `concrete_layer_input`.
   - Wires `CoarseGrid.select_mixed_rect`, `select_sparse_rect`, `separated_5_blocks_dist_gt_2d`,
     and `exists_d0_feasibility` into `StrictLayerBoxes` for all `d ≥ d₀` and `N_of_Ld L d ≥ 1`.
5. **Concrete Proposition 1 (`concrete_two_point_estimate`):**
   - Applies `FixedInterfaces.strict_local_pair` to obtain SM Eq. (S4) on actual `circuitBorn L d U`.
-/

set_option autoImplicit false

namespace Paper.Seeded.LocalEstimateConcrete

open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.LightCone Paper.FixedInterfaces
open Paper.Seeded.CoarseGrid Paper.Seeded.LocalGeometry Paper.Seeded.SwapScheduleConcrete Paper.Seeded.CircuitDisintegration
open scoped Classical

noncomputable section

/-! ## 1. Active vs. Full `flowList` Preservation & Non-Artificial Active Sites -/

/-- If `S ⊆ V_act`, `e.1 ∈ V_act`, `e.2 ∈ V_act`, and `¬ T ⊆ V_act`, then `labelWeightPts e S T = 0`. -/
theorem labelWeightPts_zero_outside {V_act : Labels} {e : Edge} {S T : Labels}
    (hS : S ⊆ V_act) (he1 : e.1 ∈ V_act) (he2 : e.2 ∈ V_act) (hT : ¬ T ⊆ V_act) :
    labelWeightPts e S T = 0 := by
  have hne1 : S ≠ T := fun h => hT (h ▸ hS)
  have hne2 : white e S ≠ T := fun h =>
    hT (h ▸ (erase_subset _ _).trans ((erase_subset _ _).trans hS))
  have hne3 : black e S ≠ T := fun h =>
    hT (h ▸ insert_subset he1 (insert_subset he2 hS))
  unfold labelWeightPts gateStep
  split_ifs <;> simp [hne1, hne2, hne3]

/-- If `a` vanishes outside `V_act.powerset` and `e` lies in `V_act`, then `stepFlow V_full e a`
equals `stepFlow V_act e a` and also vanishes outside `V_act.powerset`. -/
theorem stepFlow_subset_eq {V_act V_full : Labels} (hsub : V_act ⊆ V_full)
    {e : Edge} (he1 : e.1 ∈ V_act) (he2 : e.2 ∈ V_act)
    {a : Labels → ℝ} (hsupp : ∀ S, ¬ S ⊆ V_act → a S = 0) :
    stepFlow V_full e a = stepFlow V_act e a ∧
    (∀ T, ¬ T ⊆ V_act → stepFlow V_act e a T = 0) := by
  constructor
  · funext T
    unfold stepFlow
    symm
    refine Finset.sum_subset (Finset.powerset_mono.mpr hsub) fun S _ hnot => ?_
    rw [hsupp S (fun h => hnot (mem_powerset.mpr h)), zero_mul]
  · intro T hT
    unfold stepFlow
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [labelWeightPts_zero_outside (mem_powerset.mp hS) he1 he2 hT, mul_zero]

/-- Multi-gate `flowList` is identically invariant under adding untouched idle vertices `V_full \ V_act`. -/
theorem flowList_subset_eq {V_act V_full U : Labels} (hU : U ⊆ V_act) (hsub : V_act ⊆ V_full)
    (es : List Edge) (hes : ∀ e ∈ es, e.1 ∈ V_act ∧ e.2 ∈ V_act) :
    flowList V_act es (seedPts V_act U) = flowList V_full es (seedPts V_full U) := by
  have hseed : seedPts V_act U = seedPts V_full U := by
    funext S
    unfold seedPts
    rw [inter_eq_left.mpr hU, inter_eq_left.mpr (hU.trans hsub)]
  have hsupp0 : ∀ S, ¬ S ⊆ V_act → seedPts V_act U S = 0 := fun S hS => by
    unfold seedPts
    rw [if_neg fun h => hS (h.trans hU)]
  rw [← hseed]
  suffices ∀ (a : Labels → ℝ), (∀ S, ¬ S ⊆ V_act → a S = 0) →
      flowList V_act es a = flowList V_full es a from this _ hsupp0
  induction es with
  | nil => intro a _; rfl
  | cons e es ih =>
    intro a hsupp
    have he := hes e List.mem_cons_self
    have ⟨hstep_eq, hstep_supp⟩ := stepFlow_subset_eq hsub he.1 he.2 hsupp
    simp only [flowList, hstep_eq]
    exact ih (fun e' he' => hes e' (List.mem_cons_of_mem e he')) (stepFlow V_act e a) hstep_supp

/-- Embedding `V_act ↪ V_full` commutes with `cone` when every gate edge lies inside `V_act`. -/
theorem cone_embed_iff {V_act V_full : Type} [DecidableEq V_act] [DecidableEq V_full]
    (emb : V_act ↪ V_full) (e_act : ℕ → V_act × V_act) (t : ℕ) (A : Set V_act) (x : V_act) :
    x ∈ cone (fun j => {e_act j}) A t ↔
    emb x ∈ cone (fun j => {(emb (e_act j).1, emb (e_act j).2)}) (emb '' A) t := by
  have hmem : ∀ (k : ℕ) (y : V_full),
      y ∈ cone (fun j => {(emb (e_act j).1, emb (e_act j).2)}) (emb '' A) k ↔
      ∃ z ∈ cone (fun j => {e_act j}) A k, emb z = y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      constructor
      · rintro ⟨w, hw, hnear⟩
        obtain ⟨z, hz, rfl⟩ := (ih w).mp hw
        rcases hnear with rfl | h1 | h2
        · exact ⟨z, ⟨z, hz, Or.inl rfl⟩, rfl⟩
        · simp only [mem_singleton, Prod.mk.injEq] at h1
          exact ⟨(e_act k).2, ⟨z, hz, Or.inr (Or.inl (by simp [emb.injective h1.1]))⟩, h1.2.symm⟩
        · simp only [mem_singleton, Prod.mk.injEq] at h2
          exact ⟨(e_act k).1, ⟨z, hz, Or.inr (Or.inr (by simp [emb.injective h2.2]))⟩, h2.1.symm⟩
      · rintro ⟨z, ⟨w, hw, hnear⟩, rfl⟩
        refine ⟨emb w, (ih (emb w)).mpr ⟨w, hw, rfl⟩, ?_⟩
        rcases hnear with rfl | h1 | h2
        · exact Or.inl rfl
        · simp only [mem_singleton] at h1
          exact Or.inr (Or.inl (by simp [← h1]))
        · simp only [mem_singleton] at h2
          exact Or.inr (Or.inr (by simp [← h2]))
  rw [hmem t (emb x)]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => emb.injective hzx ▸ hz⟩

/-- Fast membership lemma for `FinalLayer.permitted` avoiding `Classical` `whnf` blowup. -/
private lemma mem_permitted_iff {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (tag : V → Fin r) (E : ℕ → Matching V) (t : ℕ) (marks : Fin r → Set (Set V)) (i : Fin r)
    (S : Piece tag i) :
    S ∈ permitted tag E t marks i ↔ ∀ A ∈ marks i, ∃ x ∈ cone E A t, x ∈ S.val := by
  classical
  simp [permitted]

/-- Downgrade `StrictBoxSchedule idle mass_full loss` to a smaller `mass_act ≤ mass_full`. -/
def strictBoxSchedule_mono {idle : ℕ} {mass_act mass_full loss : ℝ}
    (hle : mass_act ≤ mass_full) (S : StrictBoxSchedule idle mass_full loss) :
    StrictBoxSchedule idle mass_act loss where
  Z := S.Z
  forward := S.forward
  backward := {
    d := S.backward.d
    k := S.backward.k
    n := S.backward.n
    size := S.backward.size
    count := S.backward.count
    path := S.backward.path
    w := S.backward.w
    pos := S.backward.pos
    norm := S.backward.norm
    branch := hle.trans S.backward.branch
  }
  depth := S.depth

/-- **Non-Artificial Cells Are Strictly Separated From `artSides` (hence From `Pstar`):**
If `u ∈ V_cells \ artificialCells M V_cells`, every physical site `x ∈ cellSites L d u` has
`gridDist x p ≥ 20 * d > 4` for every `p ∈ artSides V`! -/
theorem non_artificial_cell_far_from_artSides {L d r0 r1 c0 c1 : ℕ}
    (hd : 4 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    {u : Point}
    (huV : u ∈ Icc r0 r1 ×ˢ Icc c0 c1)
    (hu_nonart : u ∉ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1))
    {x : Site L} (hx : x ∈ cellSites L d u) :
    farFrom (artSides (physRect L d r0 r1 c0 c1)) 4 x := by
  set M := N_of_Ld L d * K_of_d d
  set x0 := axisStart L M r0; set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0; set y1 := axisStart L M (c1 + 1) - 1
  have hK : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hN
  have hV_box : physRect L d r0 r1 c0 c1 = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hN
  have hx01 : x0 ≤ x1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0, x1]; omega
  have hy01 : y0 ≤ y1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [y0, y1]; omega
  have hx1L : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hy1L : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hu' := mem_product.mp huV
  have hu1 := mem_Icc.mp hu'.1; have hu2 := mem_Icc.mp hu'.2
  rw [cellSites_eq_boxSites (by omega : 1 ≤ d) hN u] at hx
  have hx' : axisStart L M u.1 ≤ x.1.1 ∧ x.1.1 ≤ axisStart L M (u.1 + 1) - 1 ∧
      axisStart L M u.2 ≤ x.2.1 ∧ x.2.1 ≤ axisStart L M (u.2 + 1) - 1 := (mem_filter.mp hx).2
  have hux1_pos : 1 ≤ axisStart L M (u.1 + 1) := by rw [axisStart_step]; omega
  have huy1_pos : 1 ≤ axisStart L M (u.2 + 1) := by rw [axisStart_step]; omega
  intro p hp
  rw [hV_box, artSides_boxSites_iff hx01 hy01 hx1L hy1L] at hp
  rw [gridDist_eq_natDist]
  unfold natDist
  rcases hp.2 with ⟨h0, heq⟩ | ⟨h1, heq⟩ | ⟨h0, heq⟩ | ⟨h1, heq⟩
  · have hr0_pos : 0 < r0 := Classical.byContradiction fun h => by
      have h0' : r0 = 0 := by omega
      dsimp only [x0] at h0; rw [h0', axisStart_zero] at h0; omega
    have hu_gt : r0 < u.1 := Classical.byContradiction fun h => by
      have heq_u : u.1 = r0 := by omega
      apply hu_nonart
      refine mem_filter.mpr ⟨huV, (r0 - 1, u.2), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; left; exact ⟨Or.inr (by omega), rfl⟩
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ u.1 by omega)
    have hm : 1 * (L / M) ≤ (u.1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0] at heq; omega
  · have hr1_lt : r1 + 1 < M := Classical.byContradiction fun h => by
      have h' : r1 + 1 = M := by omega
      have hL : axisStart L M (r1 + 1) = L := by rw [h', axisStart_end hM]
      dsimp only [x1] at h1; omega
    have hu_lt : u.1 < r1 := Classical.byContradiction fun h => by
      have heq_u : u.1 = r1 := by omega
      apply hu_nonart
      refine mem_filter.mpr ⟨huV, (r1 + 1, u.2), mem_sdiff.mpr ⟨grid_mem.mpr ⟨hr1_lt, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; left; exact ⟨Or.inl (by omega), rfl⟩
    have hg := axisStart_gap_ge (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - (u.1 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x1] at heq; omega
  · have hc0_pos : 0 < c0 := Classical.byContradiction fun h => by
      have h0' : c0 = 0 := by omega
      dsimp only [y0] at h0; rw [h0', axisStart_zero] at h0; omega
    have hu_gt : c0 < u.2 := Classical.byContradiction fun h => by
      have heq_u : u.2 = c0 := by omega
      apply hu_nonart
      refine mem_filter.mpr ⟨huV, (u.1, c0 - 1), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; right; exact ⟨rfl, Or.inr (by omega)⟩
    have hg := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ u.2 by omega)
    have hm : 1 * (L / M) ≤ (u.2 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [y0] at heq; omega
  · have hc1_lt : c1 + 1 < M := Classical.byContradiction fun h => by
      have h' : c1 + 1 = M := by omega
      have hL : axisStart L M (c1 + 1) = L := by rw [h', axisStart_end hM]
      dsimp only [y1] at h1; omega
    have hu_lt : u.2 < c1 := Classical.byContradiction fun h => by
      have heq_u : u.2 = c1 := by omega
      apply hu_nonart
      refine mem_filter.mpr ⟨huV, (u.1, c1 + 1), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, hc1_lt⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; right; exact ⟨rfl, Or.inl (by omega)⟩
    have hg := axisStart_gap_ge (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (c1 + 1 - (u.2 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [y1] at heq; omega

/-- Every site `x` in a non-artificial cell `u ∈ V_cells \ artificialCells M V_cells` is touched
by some terminal gate `k` of `G` in `circuitEdges L d`! -/
theorem non_artificial_cell_touched {L d r0 r1 c0 c1 : ℕ}
    (hd : 4 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (A_star : Finset (Site L)) {u : Point}
    (huV : u ∈ Icc r0 r1 ×ˢ Icc c0 c1)
    (hu_nonart : u ∉ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1))
    {x : Site L} (hx : x ∈ cellSites L d u) :
    ∃ k : Fin (circuitEdges L d).length,
      inTerminalG (physRect L d r0 r1 c0 c1)
        (Pstar (physRect L d r0 r1 c0 c1) A_star d) d (gateLayer L d k) ((circuitEdges L d).get k) ∧
      (((circuitEdges L d).get k).1 = x ∨ ((circuitEdges L d).get k).2 = x) := by
  set M := N_of_Ld L d * K_of_d d
  set x0 := axisStart L M r0; set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0; set y1 := axisStart L M (c1 + 1) - 1
  set V := physRect L d r0 r1 c0 c1
  set P_star := Pstar V A_star d
  have hK : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hN
  have hV_box : V = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hN
  have hx1_gt : x0 + 1 ≤ x1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0, x1]; omega
  have hx1L : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hxV : x ∈ V := by
    dsimp only [V]; rw [physRect_eq_biUnion_cells (by omega) hN]
    exact mem_biUnion.mpr ⟨u, huV, hx⟩
  have hfar_art : farFrom (artSides V) 4 x :=
    non_artificial_cell_far_from_artSides hd hN hr hc hrM hcM huV hu_nonart hx
  have hfar4 : farFrom P_star 4 x := fun p hp => hfar_art p (mem_filter.mp hp).1
  have hxB : x ∈ boxSites L x0 x1 y0 y1 := hV_box ▸ hxV
  have hxB' := (mem_filter.mp hxB).2
  have hex_y : ∃ y ∈ V, gridDist x y = 1 := by
    by_cases hxr : x.1.1 < x1
    · refine ⟨(⟨x.1.1 + 1, by omega⟩, x.2), by rw [hV_box]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
      rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
    · refine ⟨(⟨x.1.1 - 1, by omega⟩, x.2), by rw [hV_box]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
      rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
  obtain ⟨y, hyV, hxy⟩ := hex_y
  obtain ⟨r, hr_m⟩ := four_layers_cover_internal_edge (d - 4) hxy
  let t : ℕ := (d - 4) + r.1
  have ht_lt : t < d := by dsimp only [t]; omega
  have hfar3_y : farFrom P_star 3 y := farFrom_step hfar4 (by omega)
  have hdt : d - (t + 1) ≤ 3 := by dsimp only [t]; omega
  have hmem_layer : ∀ e : Site L × Site L,
      e ∈ matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩ →
      ∃ k : Fin (circuitEdges L d).length, gateLayer L d k = t ∧ (circuitEdges L d).get k = e := by
    intro e he
    have hmem : (t, e) ∈ circuitLayerEdges L d := by
      unfold circuitLayerEdges
      exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht_lt, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨idx, hidx⟩ := List.get_of_mem hmem
    let k : Fin (circuitEdges L d).length := ⟨idx.1, (circuitLayerEdges_length L d) ▸ idx.2⟩
    have hget := circuitLayerEdges_get_eq L d k
    have hidx_eq : (⟨k.1, (circuitLayerEdges_length L d).symm ▸ k.2⟩ : Fin (circuitLayerEdges L d).length) = idx :=
      Fin.ext rfl
    rw [hidx_eq, hidx] at hget
    exact ⟨k, (Prod.mk.inj hget).1.symm, (Prod.mk.inj hget).2.symm⟩
  rcases hr_m with he | he
  · obtain ⟨k, hkt, hke⟩ := hmem_layer (x, y) he
    refine ⟨k, ?_, Or.inl (by rw [hke])⟩
    rw [hkt, hke]
    exact ⟨hxV, hyV, farFrom_mono hfar4 (by omega), farFrom_mono hfar3_y hdt⟩
  · obtain ⟨k, hkt, hke⟩ := hmem_layer (y, x) he
    refine ⟨k, ?_, Or.inr (by rw [hke])⟩
    rw [hkt, hke]
    exact ⟨hyV, hxV, farFrom_mono hfar3_y hdt, farFrom_mono hfar4 (by omega)⟩

/-! ## 2. Serialized Multi-Rectangle Gate List & Heisenberg Cone Spread `≤ d` -/

/-- Exact characterization of the `i`-th rectangle's subsequence of the reversed terminal gate list:
it is literally `(forwardLayersPts (V_rect i) (P_star i) d 0 d).reverse`! -/
theorem heisEdgeList_filter_eq {L d r : ℕ}
    (V_rect A_star : Fin r → Finset (Site L))
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V_rect i) (V_rect j))
    (i : Fin r) :
    let G_all : Finset (Fin (circuitEdges L d).length) :=
      univ.filter fun k => ∃ j : Fin r,
        inTerminalG (V_rect j) (Pstar (V_rect j) (A_star j) d) d
          (gateLayer L d k) ((circuitEdges L d).get k)
    let gList_all : List (Fin (circuitEdges L d).length) :=
      (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all
    let t := gList_all.length
    ((List.range t).filterMap fun j =>
      if h : j < t then
        let e := (circuitEdges L d).get (gList_all.get ⟨t - 1 - j, by omega⟩)
        if e.1 ∈ V_rect i then some (siteToPoint e.1, siteToPoint e.2) else none
      else none) =
    (forwardLayersPts (V_rect i) (Pstar (V_rect i) (A_star i) d) d 0 d).reverse := by
  intro G_all gList_all t
  -- Step 1: Convert `List.range t` reversed indexing to `(gList_all.filterMap _).reverse`!
  let f : Fin (circuitEdges L d).length → Option Edge := fun k =>
    let e := (circuitEdges L d).get k
    if e.1 ∈ V_rect i then some (siteToPoint e.1, siteToPoint e.2) else none
  have hrev_range :
      ((List.range t).filterMap fun j =>
        if h : j < t then f (gList_all.get ⟨t - 1 - j, by omega⟩) else none) =
      (gList_all.filterMap f).reverse := by
    have hrange : List.range t = (List.finRange t).map Fin.val := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => by simp
    have hrev_g : gList_all.reverse = (List.finRange t).map fun j => gList_all.get ⟨t - 1 - j.1, by omega⟩ := by
      refine List.ext_getElem (by simp [t]) fun j hj1 hj2 => by
        simp only [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.get_eq_getElem]
        rfl
    rw [← List.filterMap_reverse, hrev_g, List.filterMap_map, hrange, List.filterMap_map]
    refine congrArg (fun fn => (List.finRange t).filterMap fn) ?_
    funext j; simp only [Function.comp_apply, j.2, ↓reduceDIte]
  rw [hrev_range]
  congr 1
  -- Step 2: `gList_all.filterMap f = (circuitLayerEdges L d).filterMap g = forwardLayersPts ...`!
  let g : ℕ × (Site L × Site L) → Option Edge := fun ⟨ℓ, e⟩ =>
    if inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d ℓ e then
      some (siteToPoint e.1, siteToPoint e.2)
    else none
  have hcle : circuitLayerEdges L d = (List.finRange (circuitEdges L d).length).map fun k =>
      (gateLayer L d k, (circuitEdges L d).get k) := by
    refine List.ext_getElem (by simp [circuitLayerEdges_length]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    have h := circuitLayerEdges_get_eq L d ⟨j, by simpa using hj2⟩
    simpa [List.get_eq_getElem] using h
  have hfg : gList_all.filterMap f = (circuitLayerEdges L d).filterMap g := by
    rw [hcle, List.filterMap_map]
    dsimp only [gList_all]
    rw [List.filterMap_filter]
    refine congrArg (fun fn => (List.finRange (circuitEdges L d).length).filterMap fn) ?_
    funext k
    simp only [Function.comp_apply, f, g]
    by_cases hG : inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
        (gateLayer L d k) ((circuitEdges L d).get k)
    · have hkG : k ∈ G_all := mem_filter.mpr ⟨mem_univ k, i, hG⟩
      simp only [List.get_eq_getElem] at hG ⊢
      simp [hkG, hG, hG.1]
    · by_cases hkG : k ∈ G_all
      · rcases (mem_filter.mp hkG).2 with ⟨j, hGj⟩
        have hnot : ((circuitEdges L d).get k).1 ∉ V_rect i := fun hin => by
          have hij : i = j := Classical.byContradiction fun hne =>
            Finset.disjoint_left.mp (hdisj i j hne) hin hGj.1
          exact hG (hij ▸ hGj)
        simp only [List.get_eq_getElem] at hG hnot ⊢
        simp [hkG, hG, hnot]
      · simp only [List.get_eq_getElem] at hG ⊢
        simp [hkG, hG]
  rw [hfg]
  unfold circuitLayerEdges forwardLayersPts layerEdgesPts
  rw [List.filterMap_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun ℓ _ => ?_)
  rw [List.filterMap_map]
  simp only [Function.comp_def, g, Nat.zero_add]

/-- **Heisenberg Cone Spread `≤ d` Across Serialized Terminal Gates (SM line 196):**
Partitioning the reversed terminal gate list into `d` consecutive physical layers `d - 1` down to `0`,
every layer consists of pairwise vertex-disjoint nearest-neighbor gates, so by
`SwapScheduleConcrete.cone_add` + `cone_matching_dist_one`, every `y ∈ cone E A t` satisfies
`∃ x ∈ A, ptDist (φ x) (φ y) ≤ d`! -/
theorem heisCone_dist_le_d {L d : ℕ} {V_all : Type} [DecidableEq V_all]
    (G_all : Finset (Fin (circuitEdges L d).length))
    (φ : V_all → Point)
    (e : ℕ → V_all × V_all)
    (gList_all : List (Fin (circuitEdges L d).length))
    (hgList : gList_all = (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all)
    (he_pt : ∀ j (hj : j < gList_all.length),
      φ (e j).1 = siteToPoint ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).1 ∧
      φ (e j).2 = siteToPoint ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).2)
    (he_disj_pt : ∀ j₁ j₂ (hj1 : j₁ < gList_all.length) (hj2 : j₂ < gList_all.length),
      j₁ ≠ j₂ →
      gateLayer L d (gList_all.get ⟨gList_all.length - 1 - j₁, by omega⟩) =
      gateLayer L d (gList_all.get ⟨gList_all.length - 1 - j₂, by omega⟩) →
      (e j₁).1 ≠ (e j₂).1 ∧ (e j₁).1 ≠ (e j₂).2 ∧ (e j₁).2 ≠ (e j₂).1 ∧ (e j₁).2 ≠ (e j₂).2)
    (A : Set V_all) (y : V_all)
    (hy : y ∈ cone (fun j => {e j}) A gList_all.length) :
    ∃ x ∈ A, ptDist (φ x) (φ y) ≤ d := by
  let t := gList_all.length
  -- `gList_all` is strictly increasing, hence `gateLayer` is non-decreasing along `gList_all`!
  have hg_mono : ∀ (a b : Fin t), a ≤ b →
      gateLayer L d (gList_all.get a) ≤ gateLayer L d (gList_all.get b) := by
    intro a b hab
    have hpw : gList_all.Pairwise (· < ·) := by
      rw [hgList]
      exact List.Pairwise.filter _ (by
        rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact gateLayer_mono (le_of_lt (List.pairwise_iff_getElem.mp hpw a.1 b.1 a.2 b.2 hlt))
  -- Define `layerEnd s = #{m : Fin t | d - s ≤ gateLayer (gList_all.get m)}`.
  let layerEnd (s : ℕ) : ℕ := (univ.filter fun m : Fin t => d - s ≤ gateLayer L d (gList_all.get m)).card
  have hlayer_zero : layerEnd 0 = 0 := by
    dsimp only [layerEnd]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _
    have hlt := (gateLayer_spec L d (gList_all.get m)).1
    omega
  have hlayer_d : layerEnd d = t := by
    dsimp only [layerEnd]
    have hfilt : (univ.filter fun m : Fin t => d - d ≤ gateLayer L d (gList_all.get m)) = univ := by
      ext m; simp
    rw [hfilt, card_univ, Fintype.card_fin]
  have hlayer_le_t : ∀ s, layerEnd s ≤ t := fun s =>
    (card_le_univ _).trans_eq (Fintype.card_fin t)
  have hlayer_mono : ∀ s, layerEnd s ≤ layerEnd (s + 1) := fun s =>
    card_le_card fun m hm => mem_filter.mpr ⟨mem_univ m, le_trans (by omega) (mem_filter.mp hm).2⟩
  -- Exact suffix characterization: `d - s ≤ gateLayer (gList_all.get m) ↔ t - layerEnd s ≤ m.1`!
  have hlayer_iff : ∀ s (m : Fin t),
      d - s ≤ gateLayer L d (gList_all.get m) ↔ t - layerEnd s ≤ m.1 := by
    intro s m
    let S : Finset (Fin t) := univ.filter fun q => d - s ≤ gateLayer L d (gList_all.get q)
    have hup : ∀ q₁ q₂ : Fin t, q₁ ∈ S → q₁ ≤ q₂ → q₂ ∈ S := fun q₁ q₂ h1 hle =>
      mem_filter.mpr ⟨mem_univ q₂, le_trans (mem_filter.mp h1).2 (hg_mono q₁ q₂ hle)⟩
    -- An upward-closed subset of `Fin t` equals `{q | t - S.card ≤ q.1}`!
    have hS_eq : S = univ.filter fun q : Fin t => t - S.card ≤ q.1 := by
      let U : Finset (Fin t) := univ.filter fun q : Fin t => t - S.card ≤ q.1
      have hU_card : U.card = S.card := by
        have hbij : U.card = (Ico (t - S.card) t).card := by
          refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
          · intro q hq; exact mem_Ico.mpr ⟨(mem_filter.mp hq).2, q.2⟩
          · intro q₁ _ q₂ _ h; exact Fin.ext h
          · intro n hn; exact ⟨⟨n, (mem_Ico.mp hn).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hn).1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; have := hlayer_le_t s; dsimp only [S, layerEnd] at *; omega
      refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hU_card)
      intro q hqS
      refine mem_filter.mpr ⟨mem_univ q, ?_⟩
      -- Since `q ∈ S`, all `q' ≥ q` lie in `S`, so `t - q.1 ≤ S.card`!
      have hge_sub : (univ.filter fun q' : Fin t => q.1 ≤ q'.1) ⊆ S := fun q' hq' =>
        hup q q' hqS (mem_filter.mp hq').2
      have hge_card : (univ.filter fun q' : Fin t => q.1 ≤ q'.1).card = t - q.1 := by
        have hbij : (univ.filter fun q' : Fin t => q.1 ≤ q'.1).card = (Ico q.1 t).card := by
          refine Finset.card_bij (fun q' _ => q'.1) ?_ ?_ ?_
          · intro q' hq'; exact mem_Ico.mpr ⟨(mem_filter.mp hq').2, q'.2⟩
          · intro q₁ _ q₂ _ h; exact Fin.ext h
          · intro n hn; exact ⟨⟨n, (mem_Ico.mp hn).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hn).1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have hle := card_le_card hge_sub
      rw [hge_card] at hle
      omega
    have hm_iff : m ∈ S ↔ t - S.card ≤ m.1 := by
      conv_lhs => rw [hS_eq]
      simp
    simpa only [S, layerEnd, mem_filter, mem_univ, true_and] using hm_iff
  -- Induction on `s ≤ d`: every `y ∈ cone E A (layerEnd s)` is at `ptDist ≤ s` from `A`!
  have hind : ∀ s ≤ d, ∀ y ∈ cone (fun j => {e j}) A (layerEnd s), ∃ x ∈ A, ptDist (φ x) (φ y) ≤ s := by
    intro s
    induction s with
    | zero =>
      intro _ y hy
      rw [hlayer_zero] at hy
      exact ⟨y, hy, by unfold ptDist natDist; simp⟩
    | succ s ih =>
      intro hs y hy
      have hstep : layerEnd (s + 1) = layerEnd s + (layerEnd (s + 1) - layerEnd s) := by
        have := hlayer_mono s; omega
      rw [hstep, cone_add] at hy
      have hlayer_val : ∀ k (hk : k < layerEnd (s + 1) - layerEnd s),
          gateLayer L d (gList_all.get ⟨t - 1 - (layerEnd s + k), by
            have hlt1 := hlayer_le_t (s + 1); have hmo := hlayer_mono s; dsimp only [t] at hlt1 ⊢; omega⟩) =
          d - 1 - s := fun k hk => by
        have hlt_t : layerEnd s + k < t := by
          have := hlayer_le_t (s + 1); have := hlayer_mono s; omega
        let m : Fin t := ⟨t - 1 - (layerEnd s + k), by omega⟩
        have h1 : d - (s + 1) ≤ gateLayer L d (gList_all.get m) :=
          (hlayer_iff (s + 1) m).mpr (by dsimp only [m]; omega)
        have h2 : ¬ (d - s ≤ gateLayer L d (gList_all.get m)) := fun h => by
          have := (hlayer_iff s m).mp h; dsimp only [m] at this; omega
        dsimp only [m] at h1 h2; omega
      obtain ⟨w, hw, hdw⟩ := cone_matching_dist_one e (layerEnd s) (layerEnd (s + 1) - layerEnd s)
        (fun x z => ptDist (φ x) (φ z))
        (fun x => by unfold ptDist natDist; simp)
        (fun k hk => by
          have hj : layerEnd s + k < t := by have := hlayer_le_t (s + 1); have := hlayer_mono s; omega
          have ⟨h1, h2⟩ := he_pt (layerEnd s + k) hj
          have hd1 : gridDist ((circuitEdges L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).1
              ((circuitEdges L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).2 = 1 :=
            (circuitEdges_proper (List.get_mem _ _)).2
          have hpd : ptDist (siteToPoint ((circuitEdges L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).1)
              (siteToPoint ((circuitEdges L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).2) = 1 := by
            simpa only [ptDist, siteToPoint, ← gridDist_eq_natDist] using hd1
          dsimp only [t] at hpd ⊢
          rw [h1, h2]
          exact ⟨le_of_eq hpd, le_of_eq (by unfold ptDist natDist at hpd ⊢; omega)⟩)
        (fun k₁ hk1 k₂ hk2 hne => by
          have hj1 : layerEnd s + k₁ < t := by have := hlayer_le_t (s + 1); have := hlayer_mono s; omega
          have hj2 : layerEnd s + k₂ < t := by have := hlayer_le_t (s + 1); have := hlayer_mono s; omega
          exact he_disj_pt (layerEnd s + k₁) (layerEnd s + k₂) hj1 hj2 (by omega)
            ((hlayer_val k₁ hk1).trans (hlayer_val k₂ hk2).symm))
        (cone (fun j => {e j}) A (layerEnd s)) y hy
      obtain ⟨x, hxA, hdx⟩ := ih (by omega) w hw
      exact ⟨x, hxA, (ptDist_triangle (φ x) (φ w) (φ y)).trans (by omega)⟩
  exact hind d le_rfl y (hlayer_d.symm ▸ hy)

/-! ## 3. Concrete `StrictLayerInput` Assembly Across `r` Separated Rectangles -/

/-- Helper: `form (reduced φ z) (wordZ S) = innerState` on the combined `Config V_act × A_aux` register! -/
private lemma form_reduced_wordZ_eq_innerState {L : ℕ}
    (V_act_set : Finset (Site L))
    (φ : State (Site L))
    (S_act : Finset {x : Site L // x ∈ V_act_set})
    (d_id : Finset {x : Site L // x ∉ V_act_set}) :
    let V_act := {x : Site L // x ∈ V_act_set}
    let A_aux := Config {x : Site L // x ∉ V_act_set}
    let merge : Config V_act → A_aux → Config (Site L) := fun x_act x_aux v =>
      if hv : v ∈ V_act_set then x_act ⟨v, hv⟩ else x_aux ⟨v, hv⟩
    let φ_act : Config V_act → A_aux → ℂ := fun x_act x_aux => φ (merge x_act x_aux)
    let z_act : A_aux → ℝ := fun x_aux => ∏ v ∈ d_id, if x_aux v = 1 then (-1 : ℝ) else 1
    let S_full : Finset (Site L) := (S_act.image Subtype.val) ∪ (d_id.image Subtype.val)
    (form (reduced φ_act z_act) (wordZ S_act)).re = (innerState φ (applyZ S_full φ)).re := by
  intro V_act A_aux merge φ_act z_act S_full
  have hstr_diag : ∀ x y : Config V_act,
      stringEntry (wordZ S_act) x y =
      if x = y then ((∏ v ∈ S_act, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := fun x y => by
    unfold stringEntry wordZ
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hterm : ∀ v : V_act, pauli (if v ∈ S_act then 3 else 0) (x v) (x v) =
          if v ∈ S_act then ((if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 1 := fun v => by
        by_cases hv : v ∈ S_act
        · simp only [hv, ↓reduceIte]
          match x v with
          | ⟨0, _⟩ => simp [pauli]
          | ⟨1, _⟩ => simp [pauli]
        · simp only [hv, ↓reduceIte]
          match x v with
          | ⟨0, _⟩ => simp [pauli]
          | ⟨1, _⟩ => simp [pauli]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const_one, mul_one]
      push_cast; rfl
    · rw [if_neg hxy]
      have hex : ∃ v : V_act, x v ≠ y v := Classical.byContradiction fun h =>
        hxy (funext fun v => Classical.byContradiction fun hne => h ⟨v, hne⟩)
      obtain ⟨v, hv⟩ := hex
      refine Finset.prod_eq_zero (mem_univ v) ?_
      by_cases hvs : v ∈ S_act
      · simp only [hvs, ↓reduceIte]
        match hx : x v, hy : y v with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (hx.trans hy.symm) hv
        | ⟨0, _⟩, ⟨1, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (hx.trans hy.symm) hv
      · simp only [hvs, ↓reduceIte]
        match hx : x v, hy : y v with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (hx.trans hy.symm) hv
        | ⟨0, _⟩, ⟨1, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (hx.trans hy.symm) hv
  -- Collapse `form` to diagonal `x = y`, then reindex `(x_act, x_aux) ≃ Config (Site L)`!
  have hform_eq : form (reduced φ_act z_act) (wordZ S_act) = innerState φ (applyZ S_full φ) := by
    unfold form
    have hdiag : ∀ x : Config V_act,
        (∑ y : Config V_act, reduced φ_act z_act x y * stringEntry (wordZ S_act) x y) =
        reduced φ_act z_act x x * ((∏ v ∈ S_act, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) := fun x => by
      rw [Finset.sum_eq_single x]
      · rw [hstr_diag x x, if_pos rfl]
      · intro y _ hyx; rw [hstr_diag x y, if_neg hyx.symm, mul_zero]
      · intro h; exact absurd (mem_univ x) h
    simp_rw [hdiag, reduced, Matrix.of_apply, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let eqv : (Config V_act × A_aux) ≃ Config (Site L) := {
      toFun := fun p => merge p.1 p.2
      invFun := fun x => (fun v => x v.1, fun w => x w.1)
      left_inv := fun ⟨x_act, x_aux⟩ => by
        apply Prod.ext
        · funext v; simp [merge, v.2]
        · funext w; simp [merge, w.2]
      right_inv := fun x => by
        funext v; by_cases hv : v ∈ V_act_set <;> simp [merge, hv]
    }
    unfold innerState
    rw [← Equiv.sum_comp eqv (fun x : Config (Site L) =>
      star (φ x) * (applyZ S_full φ x))]
    apply sum_congr rfl
    rintro ⟨x_act, x_aux⟩ _
    dsimp only [eqv, Equiv.coe_fn_mk, φ_act, z_act, applyZ]
    have hdisj_sd : Disjoint (S_act.image Subtype.val) (d_id.image Subtype.val) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rcases mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases mem_image.mp h2 with ⟨b, _, hb⟩
      exact b.2 (hb ▸ a.2)
    have hprod_S : (∏ v ∈ S_full, if merge x_act x_aux v = 1 then (-1 : ℝ) else 1) =
        (∏ v ∈ S_act, if x_act v = 1 then (-1 : ℝ) else 1) *
        (∏ v ∈ d_id, if x_aux v = 1 then (-1 : ℝ) else 1) := by
      dsimp only [S_full]
      rw [Finset.prod_union hdisj_sd]
      congr 1
      · rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        exact prod_congr rfl fun v _ => by simp [merge, v.2]
      · rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        exact prod_congr rfl fun v _ => by simp [merge, v.2]
    rw [hprod_S]; push_cast; ring
  exact congrArg Complex.re hform_eq

/-- Active-register `StrictBoxSchedule` transferred from `SwapScheduleConcrete.concrete_box_schedule`
on the full rectangle `V_full` down to the active subset `V_act = V_full \ J_union`! -/
private theorem concrete_active_box_schedule {L d r : ℕ}
    (r0 r1 c0 c1 : Fin r → ℕ)
    (A_cells : Fin r → Finset Point)
    (hd16 : 16 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (hscale : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (hrect_ok : ∀ i : Fin r,
      r0 i ≤ r1 i ∧ c0 i ≤ c1 i ∧
      r1 i < N_of_Ld L d * K_of_d d ∧ c1 i < N_of_Ld L d * K_of_d d ∧
      A_cells i ⊆ Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i) ∧
      (physRect L d (r0 i) (r1 i) (c0 i) (c1 i)).card ≤ (120 * d * K_of_d d) ^ 2 ∧
      (A_cells i).card ≤ 18 * d ∧
      (A_cells i).card ≤ 2 * ((Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i)) \ A_cells i).card ∧
      2 * (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card ≤
        (A_cells i).card ∧
      (idleBound (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d)
          (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card d : ℝ) * log 2 +
        forwardCostBound (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d)
          (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card d +
        2 * lossOfD d ≤ swapPenalty (d / 8) (A_cells i).card)
    (hdisj_V : ∀ i j : Fin r, i ≠ j →
      Disjoint (physRect L d (r0 i) (r1 i) (c0 i) (c1 i)) (physRect L d (r0 j) (r1 j) (c0 j) (c1 j)))
    (V_act_set : Finset (Site L))
    (hV_act_sub : V_act_set ⊆ univ.biUnion fun i => physRect L d (r0 i) (r1 i) (c0 i) (c1 i))
    (hV_act_eq : ∀ x ∈ univ.biUnion (fun i => physRect L d (r0 i) (r1 i) (c0 i) (c1 i)),
      x ∈ V_act_set ↔ ∃ k : Fin (circuitEdges L d).length,
        (∃ i : Fin r, inTerminalG (physRect L d (r0 i) (r1 i) (c0 i) (c1 i))
          (Pstar (physRect L d (r0 i) (r1 i) (c0 i) (c1 i)) ((A_cells i).biUnion (cellSites L d)) d)
          d (gateLayer L d k) ((circuitEdges L d).get k)) ∧
        (((circuitEdges L d).get k).1 = x ∨ ((circuitEdges L d).get k).2 = x))
    (U_act : Finset {x : Site L // x ∈ V_act_set})
    (hU_act_sub : ∀ v ∈ U_act, ∀ i : Fin r, v.1 ∈ physRect L d (r0 i) (r1 i) (c0 i) (c1 i) →
      v.1 ∈ (A_cells i).biUnion (cellSites L d))
    (idle : Fin r → ℕ)
    (hidle : ∀ i : Fin r, idle i ≤
      idleBound (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d)
        (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card d)
    (tag_act : {x : Site L // x ∈ V_act_set} → Fin r)
    (htag_act : ∀ v : {x : Site L // x ∈ V_act_set},
      v.1 ∈ physRect L d (r0 (tag_act v)) (r1 (tag_act v)) (c0 (tag_act v)) (c1 (tag_act v)))
    (e_act : ℕ → {x : Site L // x ∈ V_act_set} × {x : Site L // x ∈ V_act_set})
    (t : ℕ)
    (G_all : Finset (Fin (circuitEdges L d).length))
    (hG_all : G_all = univ.filter fun k => ∃ i : Fin r,
      inTerminalG (physRect L d (r0 i) (r1 i) (c0 i) (c1 i))
        (Pstar (physRect L d (r0 i) (r1 i) (c0 i) (c1 i)) ((A_cells i).biUnion (cellSites L d)) d)
        d (gateLayer L d k) ((circuitEdges L d).get k))
    (gList_all : List (Fin (circuitEdges L d).length))
    (hgList : gList_all = (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all)
    (ht : t = gList_all.length)
    (he_act : ∀ j (hj : j < t),
      (e_act j).1.1 = ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).1 ∧
      (e_act j).2.1 = ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).2)
    (inside_act : ∀ j < t, tag_act (e_act j).1 = tag_act (e_act j).2)
    (marks_act : Fin r → Set (Set {x : Site L // x ∈ V_act_set}))
    (hmarks_act : ∀ i, marks_act i =
      {A | ∃ u ∈ A_cells i \ artificialCells (N_of_Ld L d * K_of_d d) (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i)),
        A = {v : {x : Site L // x ∈ V_act_set} | v.1 ∈ cellSites L d u}})
    (i : Fin r) :
    Nonempty (StrictBoxSchedule (idle i)
      (∑ h ∈ permitted tag_act (fun j => {e_act j}) t marks_act i,
        localWeight tag_act U_act e_act t i h)
      (lossOfD d)) := by
  let V_rect : Fin r → Finset (Site L) := fun j => physRect L d (r0 j) (r1 j) (c0 j) (c1 j)
  let A_star : Fin r → Finset (Site L) := fun j => (A_cells j).biUnion (cellSites L d)
  let V_union : Finset (Site L) := univ.biUnion V_rect
  let V_full := {x : Site L // x ∈ V_union}
  let V_act := {x : Site L // x ∈ V_act_set}
  let emb : V_act ↪ V_full :=
    ⟨fun v => ⟨v.1, hV_act_sub v.2⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : V_full → Site L) h)⟩
  let tag_full : V_full → Fin r := fun v => (mem_biUnion.mp v.2).choose
  have htag_full_mem : ∀ v : V_full, v.1 ∈ V_rect (tag_full v) := fun v =>
    (mem_biUnion.mp v.2).choose_spec.2
  have htag_full_eq : ∀ (v : V_full) (j : Fin r), v.1 ∈ V_rect j → tag_full v = j := fun v j hv =>
    Classical.byContradiction fun hne => Finset.disjoint_left.mp (hdisj_V _ _ hne) (htag_full_mem v) hv
  have htag_emb : ∀ v : V_act, tag_full (emb v) = tag_act v := fun v =>
    htag_full_eq (emb v) (tag_act v) (htag_act v)
  let U_full : Finset V_full := U_act.image emb
  let e_full : ℕ → V_full × V_full := fun j => (emb (e_act j).1, emb (e_act j).2)
  have inside_full : ∀ j < t, tag_full (e_full j).1 = tag_full (e_full j).2 := fun j hj => by
    dsimp only [e_full]; rw [htag_emb, htag_emb]; exact inside_act j hj
  let marks_full : Fin r → Set (Set V_full) := fun j =>
    {A | ∃ u ∈ A_cells j \ artificialCells (N_of_Ld L d * K_of_d d) (Icc (r0 j) (r1 j) ×ˢ Icc (c0 j) (c1 j)),
      A = {v : V_full | v.1 ∈ cellSites L d u}}
  -- Check that for every `u ∈ A_cells i \ artificialCells`, `emb '' {v : V_act | v.1 ∈ cellSites u} = {v : V_full | v.1 ∈ cellSites u}`!
  have hmark_img : ∀ u ∈ A_cells i \ artificialCells (N_of_Ld L d * K_of_d d) (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i)),
      emb '' {v : V_act | v.1 ∈ cellSites L d u} = {v : V_full | v.1 ∈ cellSites L d u} := by
    intro u hu
    have ⟨huA, hu_nonart⟩ := mem_sdiff.mp hu
    have hr_ok := hrect_ok i
    have huV : u ∈ Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i) := hr_ok.2.2.2.2.1 huA
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      obtain ⟨k, hkG, hktouch⟩ := non_artificial_cell_touched (by omega) hN hr_ok.1 hr_ok.2.1
        hr_ok.2.2.1 hr_ok.2.2.2.1 (A_star i) huV hu_nonart hv
      have hv_act : v.1 ∈ V_act_set := (hV_act_eq v.1 v.2).mpr ⟨k, ⟨i, hkG⟩, hktouch⟩
      exact ⟨⟨v.1, hv_act⟩, hv, Subtype.ext rfl⟩
  -- 1. Build `StrictBoxSchedule` on `V_full` via `SwapScheduleConcrete.concrete_box_schedule`!
  let φ_full : V_full → Point := fun v => siteToPoint v.1
  let φ_act : V_act → Point := fun v => siteToPoint v.1
  have hr_ok := hrect_ok i
  have hsched_full : Nonempty (StrictBoxSchedule (idle i)
      (∑ h ∈ permitted tag_full (fun j => {e_full j}) t marks_full i,
        localWeight tag_full U_full e_full t i h) (lossOfD d)) := by
    refine concrete_box_schedule hd16 hN hr_ok.1 hr_ok.2.1 hr_ok.2.2.1 hr_ok.2.2.2.1 (A_cells i)
      hr_ok.2.2.2.2.1 hr_ok.2.2.2.2.2.1 hr_ok.2.2.2.2.2.2.1 hr_ok.2.2.2.2.2.2.2.1
      halpha_pos halpha_le hscale hr_ok.2.2.2.2.2.2.2.2.1 hr_ok.2.2.2.2.2.2.2.2.2 (hidle i)
      tag_full U_full e_full t inside_full marks_full i φ_full
      (fun x y _ _ h => Subtype.ext (siteToPoint_injective L h)) ?_ ?_ ?_ ?_
    · -- `hV_eq`:
      ext p; simp only [mem_image, mem_filter, mem_univ, true_and, φ_full]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, hv ▸ htag_full_mem v, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, mem_biUnion.mpr ⟨i, mem_univ i, hx⟩⟩, htag_full_eq _ i hx, rfl⟩
    · -- `hU_sub`:
      intro p hp
      rcases mem_image.mp hp with ⟨v, hv, rfl⟩
      have ⟨hvU, hvt⟩ := mem_filter.mp hv
      rcases mem_image.mp hvU with ⟨w, hwU, rfl⟩
      exact mem_image_of_mem _ (hU_act_sub w hwU i (hvt ▸ htag_full_mem (emb w)))
    · -- `hes_eq`:
      have hheis := heisEdgeList_filter_eq (d := d) V_rect A_star hdisj_V i
      have hlist_eq : ((List.range t).filterMap fun j =>
          if tag_full (e_full j).1 = i then some (φ_full (e_full j).1, φ_full (e_full j).2) else none) =
          ((List.range gList_all.length).filterMap fun j =>
            if h : j < gList_all.length then
              let e := (circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)
              if e.1 ∈ V_rect i then some (siteToPoint e.1, siteToPoint e.2) else none
            else none) := by
        subst ht
        have hfm_congr : ∀ (l : List ℕ) (f₁ f₂ : ℕ → Option Edge),
            (∀ a ∈ l, f₁ a = f₂ a) → l.filterMap f₁ = l.filterMap f₂ := by
          intro l f₁ f₂ h; induction l with
          | nil => rfl
          | cons a tl ih =>
            simp only [List.filterMap_cons, h a (by simp)]
            rw [ih fun x hx => h x (by simp [hx])]
        refine hfm_congr _ _ _ fun j hj => ?_
        have hlt : j < gList_all.length := List.mem_range.mp hj
        have ⟨h1, h2⟩ := he_act j hlt
        simp only [hlt, ↓reduceDIte, e_full, φ_full, emb, Function.Embedding.coeFn_mk]
        have htag_iff : tag_full ⟨(e_act j).1.1, hV_act_sub (e_act j).1.2⟩ = i ↔
            ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).1 ∈ V_rect i := by
          constructor
          · intro ht'; rw [← h1]; exact ht' ▸ htag_full_mem ⟨(e_act j).1.1, hV_act_sub (e_act j).1.2⟩
          · intro hmem; exact htag_full_eq _ i (h1.symm ▸ hmem)
        by_cases hcond : ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).1 ∈ V_rect i
        · rw [if_pos (htag_iff.mpr hcond), if_pos hcond, h1, h2]
        · rw [if_neg (fun h => hcond (htag_iff.mp h)), if_neg hcond]
      rw [hlist_eq]
      subst hgList; subst hG_all; exact hheis
    · -- `hmarks_perm`:
      intro h hh u hu
      have hA_mem : {v : V_full | v.1 ∈ cellSites L d u} ∈ marks_full i := ⟨u, hu, rfl⟩
      obtain ⟨y, hy_cone, hy_h⟩ := (mem_permitted_iff tag_full (fun j => {e_full j}) t marks_full i h).mp hh _ hA_mem
      have hcone_d := heisCone_dist_le_d G_all φ_full e_full gList_all hgList
        (fun j hj => by
          have ⟨h1, h2⟩ := he_act j (ht.symm ▸ hj)
          exact ⟨congrArg siteToPoint h1, congrArg siteToPoint h2⟩)
        (fun j₁ j₂ hj1 hj2 hne hlay => by
          have ⟨ha1, ha2⟩ := he_act j₁ (ht.symm ▸ hj1)
          have ⟨hb1, hb2⟩ := he_act j₂ (ht.symm ▸ hj2)
          have hpw : gList_all.Pairwise (· < ·) := by
            rw [hgList]; exact List.Pairwise.filter _ (by
              rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simpa using hab)
          have hk_ne : gList_all.get ⟨gList_all.length - 1 - j₁, by omega⟩ ≠
              gList_all.get ⟨gList_all.length - 1 - j₂, by omega⟩ := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ne_of_gt (List.pairwise_iff_getElem.mp hpw _ _ (by omega) (by omega) (by omega))
            · exact ne_of_lt (List.pairwise_iff_getElem.mp hpw _ _ (by omega) (by omega) (by omega))
          have hsd := same_layer_disjoint hk_ne hlay
          refine ⟨fun h => hsd.1 (ha1.symm.trans ((congrArg Subtype.val h).trans hb1)),
                  fun h => hsd.2.1 (ha1.symm.trans ((congrArg Subtype.val h).trans hb2)),
                  fun h => hsd.2.2.1 (ha2.symm.trans ((congrArg Subtype.val h).trans hb1)),
                  fun h => hsd.2.2.2 (ha2.symm.trans ((congrArg Subtype.val h).trans hb2))⟩)
        {v : V_full | v.1 ∈ cellSites L d u} y (ht ▸ hy_cone)
      obtain ⟨x, hxA, hdist⟩ := hcone_d
      exact ⟨x.1, hxA, φ_full y, mem_image_of_mem _ hy_h, hdist⟩
  -- 2. Compare `∑ h ∈ permitted_act, localWeight_act h ≤ ∑ h ∈ permitted_full, localWeight_full h`!
  obtain ⟨S_full⟩ := hsched_full
  refine ⟨strictBoxSchedule_mono ?_ S_full⟩
  let embPiece : Piece tag_act i → Piece tag_full i := fun h =>
    ⟨h.val.image emb, mem_powerset.mpr fun v hv => by
      rcases mem_image.mp hv with ⟨w, hw, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (htag_emb w).trans (mem_filter.mp (mem_powerset.mp h.2 hw)).2⟩⟩
  have hemb_inj : Set.InjOn embPiece (↑(permitted tag_act (fun j => {e_act j}) t marks_act i) : Set (Piece tag_act i)) := by
    intro h₁ _ h₂ _ heq
    apply Subtype.ext; ext x
    have hm : emb x ∈ (embPiece h₁).val ↔ emb x ∈ (embPiece h₂).val := by rw [heq]
    simpa only [embPiece, mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hm
  have hemb_lw : ∀ h ∈ permitted tag_act (fun j => {e_act j}) t marks_act i,
      localWeight tag_act U_act e_act t i h = localWeight tag_full U_full e_full t i (embPiece h) := by
    intro h _
    rw [localWeight_eq_flowList tag_act U_act e_act t inside_act i φ_act
          (fun x y _ _ heq => Subtype.ext (siteToPoint_injective L heq)),
        localWeight_eq_flowList tag_full U_full e_full t inside_full i φ_full
          (fun x y _ _ heq => Subtype.ext (siteToPoint_injective L heq))]
    have hV_sub : (univ.filter fun x : V_act => tag_act x = i).image φ_act ⊆
        (univ.filter fun x : V_full => tag_full x = i).image φ_full := fun p hp => by
      rcases mem_image.mp hp with ⟨v, hv, rfl⟩
      exact mem_image.mpr ⟨emb v, mem_filter.mpr ⟨mem_univ _, (htag_emb v).trans (mem_filter.mp hv).2⟩, rfl⟩
    have hU_eq : (U_act.filter fun x : V_act => tag_act x = i).image φ_act =
        (U_full.filter fun x : V_full => tag_full x = i).image φ_full := by
      ext p; simp only [U_full, mem_image, mem_filter]
      constructor
      · rintro ⟨v, ⟨hvU, hvt⟩, rfl⟩
        exact ⟨emb v, ⟨⟨v, hvU, rfl⟩, (htag_emb v).trans hvt⟩, rfl⟩
      · rintro ⟨w, ⟨⟨v, hvU, rfl⟩, hwt⟩, rfl⟩
        exact ⟨v, ⟨hvU, (htag_emb v).symm.trans hwt⟩, rfl⟩
    have hes_same : ((List.range t).filterMap fun j =>
          if tag_act (e_act j).1 = i then some (φ_act (e_act j).1, φ_act (e_act j).2) else none) =
        ((List.range t).filterMap fun j =>
          if tag_full (e_full j).1 = i then some (φ_full (e_full j).1, φ_full (e_full j).2) else none) := by
      refine congrArg (fun f => (List.range t).filterMap f) (funext fun j => ?_)
      simp only [e_full, htag_emb]; rfl
    have himg_eq : (embPiece h).val.image φ_full = h.val.image φ_act := by
      ext p; simp [embPiece, φ_full, φ_act, emb]
    rw [himg_eq, ← hU_eq, ← hes_same]
    refine congrFun (flowList_subset_eq ?_ hV_sub _ ?_) (h.val.image φ_act)
    · exact image_subset_image fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
    · intro ed hed
      rcases List.mem_filterMap.mp hed with ⟨j, hj, hsome⟩
      split_ifs at hsome with hti
      injection hsome with heq; subst heq
      have hti2 : tag_act (e_act j).2 = i := (inside_act j (List.mem_range.mp hj)).symm.trans hti
      exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hti⟩),
             mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hti2⟩)⟩
  rw [sum_congr rfl hemb_lw, ← Finset.sum_image hemb_inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => local_nonneg tag_full U_full e_full t i h)
  intro h' hh'
  rcases mem_image.mp hh' with ⟨h, hh, rfl⟩
  refine (mem_permitted_iff tag_full (fun j => {e_full j}) t marks_full i (embPiece h)).mpr fun A hA => ?_
  rcases hA with ⟨u, hu, rfl⟩
  have hA_act : {v : V_act | v.1 ∈ cellSites L d u} ∈ marks_act i := by rw [hmarks_act i]; exact ⟨u, hu, rfl⟩
  obtain ⟨x, hx_cone, hx_h⟩ := (mem_permitted_iff tag_act (fun j => {e_act j}) t marks_act i h).mp hh _ hA_act
  refine ⟨emb x, ?_, mem_image_of_mem _ hx_h⟩
  rw [← hmark_img u hu]
  exact (cone_embed_iff emb e_act t _ x).mp hx_cone

/-- Factored sum identity linking the terminal-disintegration `keep_in` sum to the active-register
`selected * heisAvg` sum via `output_twirl_selected`, keeping `concrete_layer_input` well below
heartbeat limits. -/
private lemma layer_input_sum_eq {L d r : ℕ}
    (G_all : Finset (Fin (circuitEdges L d).length))
    (V_act_set A_kept : Finset (Site L))
    (hk_endpoints_act : ∀ k ∈ G_all,
      ((circuitEdges L d).get k).1 ∈ V_act_set ∧ ((circuitEdges L d).get k).2 ∈ V_act_set)
    (keep_in : Finset {x : Site L // x ∈ A_kept} → Prop)
    [DecidablePred keep_in]
    (marks_act : Fin r → Set (Set {x : Site L // x ∈ V_act_set}))
    {Ξ : Type} [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ_cond : Ξ → State (Site L))
    (hψ_meas : ∀ x, Measurable (fun ξ => ψ_cond ξ x))
    (hgList_act_touch : ∀ v : {x : Site L // x ∈ V_act_set},
      let gList_all := (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all
      let gList_act : List ({x : Site L // x ∈ V_act_set} × {x : Site L // x ∈ V_act_set}) :=
        gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
          have hk : k.1 ∈ G_all := by simpa [gList_all] using (List.mem_filter.mp k.2).2
          have hact := hk_endpoints_act k.1 hk
          (⟨((circuitEdges L d).get k.1).1, hact.1⟩, ⟨((circuitEdges L d).get k.1).2, hact.2⟩)
      (touchingIndices gList_act v).Nonempty)
    (hfam_hits : ∀ (d_id : Finset {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set})
      (S : Finset {x : Site L // x ∈ V_act_set}),
      S ∈ ((univ.filter fun v : {x : Site L // x ∈ V_act_set} => v.1 ∈ A_kept).powerset.filter fun S_act =>
        keep_in (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
          (∃ v ∈ S_act, v.1 = a.1) ∨ (∃ w ∈ d_id, w.1 = a.1))) →
      hitsAll marks_act S) :
    let V_act := {x : Site L // x ∈ V_act_set}
    let A_aux := Config {x : Site L // x ∉ V_act_set}
    let D := Finset {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set}
    let merge : Config V_act → A_aux → Config (Site L) := fun x_act x_aux v =>
      if hv : v ∈ V_act_set then x_act ⟨v, hv⟩ else x_aux ⟨v, hv⟩
    let ψ_act : Ξ → Config V_act → A_aux → ℂ := fun ξ x_act x_aux => ψ_cond ξ (merge x_act x_aux)
    let z_act : D → A_aux → ℝ := fun d_id x_aux =>
      ∏ v ∈ d_id, if x_aux ⟨v.1, v.2.2⟩ = 1 then (-1 : ℝ) else 1
    let gList_all : List (Fin (circuitEdges L d).length) :=
      (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (circuitEdges L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    let gList_act : List (V_act × V_act) :=
      gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
        have hk : k.1 ∈ G_all := by simpa [gList_all] using (List.mem_filter.mp k.2).2
        have hact := hk_endpoints_act k.1 hk
        (⟨((circuitEdges L d).get k.1).1, hact.1⟩, ⟨((circuitEdges L d).get k.1).2, hact.2⟩)
    let U_act : Finset V_act := univ.filter fun v : V_act => v.1 ∈ A_kept
    let combineSD (S_act : Finset V_act) (d_id : D) : Finset {x : Site L // x ∈ A_kept} :=
      univ.filter fun a => (∃ v ∈ S_act, v.1 = a.1) ∨ (∃ w ∈ d_id, w.1 = a.1)
    let family : D → Finset (Finset V_act) := fun d_id =>
      U_act.powerset.filter fun S_act => keep_in (combineSD S_act d_id)
    (∑ S ∈ univ.filter keep_in,
      ∫ ξ, (∫ U_G,
        ((innerState (applyG U_G (ψ_cond ξ))
          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
        ∂circuitHaar ↥G_all) ∂μ₀) =
    ∑ d_id : D, ∑ p : Word V_act,
      selected U_act marks_act (family d_id) p * heisAvg μ₀ ψ_act (z_act d_id) gList_act 0 p := by
  intro V_act A_aux D merge ψ_act z_act gList_all applyG gList_act U_act combineSD family
  have _ := hψ_meas
  have hgList_act_len : gList_act.length = gList_all.length := by simp [gList_act]
  have hgList_act_prop : ∀ e ∈ gList_act, e.1 ≠ e.2 := by
    intro e he
    simp only [gList_act, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨k, _, rfl⟩
    intro heq
    exact (circuitEdges_proper (List.get_mem _ k)).1 (congrArg Subtype.val heq)
  have hfam_sub : ∀ d_id, ∀ S ∈ family d_id, S ⊆ U_act := fun _ _ hS =>
    mem_powerset.mp (mem_filter.mp hS).1
  have hrhs_twirl : ∀ d_id : D,
      (∑ p : Word V_act,
        selected U_act marks_act (family d_id) p * heisAvg μ₀ ψ_act (z_act d_id) gList_act 0 p) =
      ∑ S_act ∈ family d_id, heisAvg μ₀ ψ_act (z_act d_id) gList_act 0 (wordZ S_act) := fun d_id =>
    (output_twirl_selected μ₀ ψ_act (z_act d_id) gList_act hgList_act_prop hgList_act_touch
      U_act marks_act (family d_id) (hfam_sub d_id) (hfam_hits d_id)).symm
  simp_rw [hrhs_twirl]
  rw [Finset.sum_sigma']
  let splitS (S : Finset {x : Site L // x ∈ A_kept}) : Σ _d : D, Finset V_act :=
    ⟨univ.filter fun w : {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set} => ⟨w.1, w.2.1⟩ ∈ S,
     univ.filter fun v : V_act => ∃ a ∈ S, a.1 = v.1⟩
  refine Finset.sum_bij (fun S _ => splitS S) ?_ ?_ ?_ ?_
  · intro S hS
    have hkeepS : keep_in S := (mem_filter.mp hS).2
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_powerset.mpr fun v hv => ?_, ?_⟩⟩
    · rcases (mem_filter.mp hv).2 with ⟨a, _, hav⟩
      exact mem_filter.mpr ⟨mem_univ v, hav ▸ a.2⟩
    · have hcomb_eq : combineSD (splitS S).2 (splitS S).1 = S := by
        ext a
        simp only [combineSD, splitS, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨v, ⟨b, hbS, hbv⟩, hva⟩ | ⟨w, hwS, hwa⟩)
          · exact (Subtype.ext (hbv.trans hva)) ▸ hbS
          · have hwa' : (⟨w.1, w.2.1⟩ : {x : Site L // x ∈ A_kept}) = a := Subtype.ext hwa
            exact hwa' ▸ (mem_filter.mp hwS).2
        · intro haS
          by_cases hva : a.1 ∈ V_act_set
          · exact Or.inl ⟨⟨a.1, hva⟩, ⟨a, haS, rfl⟩, rfl⟩
          · exact Or.inr ⟨⟨a.1, a.2, hva⟩, mem_filter.mpr ⟨mem_univ _, haS⟩, rfl⟩
      rw [hcomb_eq]; exact hkeepS
  · intro S₁ _ S₂ _ heq
    ext a
    by_cases hva : a.1 ∈ V_act_set
    · have h2 : (⟨a.1, hva⟩ : V_act) ∈ (splitS S₁).2 ↔ ⟨a.1, hva⟩ ∈ (splitS S₂).2 := by
        have := congrArg Sigma.snd heq; dsimp only at this; rw [this]
      simp only [splitS, mem_filter, mem_univ, true_and] at h2
      exact ⟨fun h => by rcases h2.mp ⟨a, h, rfl⟩ with ⟨b, hb, hba⟩; exact (Subtype.ext hba) ▸ hb,
             fun h => by rcases h2.mpr ⟨a, h, rfl⟩ with ⟨b, hb, hba⟩; exact (Subtype.ext hba) ▸ hb⟩
    · have h1 : (⟨a.1, a.2, hva⟩ : {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set}) ∈ (splitS S₁).1 ↔
          ⟨a.1, a.2, hva⟩ ∈ (splitS S₂).1 := by
        have := congrArg Sigma.fst heq; dsimp only at this; rw [this]
      dsimp only [splitS] at h1
      rw [mem_filter, mem_filter] at h1
      simpa only [mem_univ, true_and, Subtype.eta] using h1
  · rintro ⟨d_id, S_act⟩ hp
    have hS_fam := (mem_sigma.mp hp).2
    have hS_sub : S_act ⊆ U_act := mem_powerset.mp (mem_filter.mp hS_fam).1
    have hkeep_comb : keep_in (combineSD S_act d_id) := (mem_filter.mp hS_fam).2
    refine ⟨combineSD S_act d_id, mem_filter.mpr ⟨mem_univ _, hkeep_comb⟩, ?_⟩
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · ext w
      simp only [splitS, combineSD, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨v, _, hvw⟩ | ⟨u, hu, huw⟩)
        · exact absurd (hvw ▸ v.2) w.2.2
        · exact (Subtype.ext huw) ▸ hu
      · intro hw; exact Or.inr ⟨w, hw, rfl⟩
    · ext v
      simp only [splitS, combineSD, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨u, hu, hua⟩ | ⟨w, _, hwa⟩, hav⟩
        · exact (Subtype.ext (hua.trans hav)) ▸ hu
        · exact absurd (hwa.trans hav ▸ v.2) w.2.2
      · intro hv
        have hva : v.1 ∈ A_kept := (mem_filter.mp (hS_sub hv)).2
        exact ⟨⟨v.1, hva⟩, Or.inl ⟨v, hv, rfl⟩, rfl⟩
  · intro S _
    dsimp only [heisAvg]
    simp only [Nat.sub_zero]
    apply integral_congr_ae; refine Filter.Eventually.of_forall fun ξ => ?_
    have hg_nodup : gList_all.Nodup := (List.nodup_finRange _).filter _
    have hg_mem_iff : ∀ k : Fin (circuitEdges L d).length, k ∈ gList_all ↔ k ∈ G_all := fun k => by
      simp [gList_all]
    let fG : Fin gList_act.length → ↥G_all := fun idx =>
      let k := gList_all.get ⟨idx.1, hgList_act_len ▸ idx.2⟩
      ⟨k, (hg_mem_iff k).mp (List.get_mem _ _)⟩
    have hfG_bij : Function.Bijective fG := by
      constructor
      · intro i j hij
        have hval : gList_all[i.1]'(hgList_act_len ▸ i.2) = gList_all[j.1]'(hgList_act_len ▸ j.2) :=
          congrArg Subtype.val hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hg_nodup).mp hval)
      · intro k
        obtain ⟨idx, hidx⟩ := List.get_of_mem ((hg_mem_iff k.1).mpr k.2)
        exact ⟨⟨idx.1, hgList_act_len.symm ▸ idx.2⟩, Subtype.ext hidx⟩
    let eG : ↥G_all ≃ Fin gList_act.length := (Equiv.ofBijective fG hfG_bij).symm
    have hmpG := measurePreserving_circuitHaar_equiv eG
    have hst_eq : ∀ U_G : ↥G_all → Gate EdgeSpace,
        applyPrefixAux gList_act gList_act.length le_rfl (fun idx => U_G (eG.symm idx)) (ψ_act ξ) =
        fun x_act x_aux => applyG U_G (ψ_cond ξ) (merge x_act x_aux) := fun U_G => by
      have hstep : ∀ (gs : List (Fin (circuitEdges L d).length))
          (hgs : ∀ k ∈ gs, k ∈ G_all) (ψ : State (Site L)) (x_act : Config V_act) (x_aux : A_aux),
          applyGateList (gs.attach.map fun (k : {x // x ∈ gs}) =>
            have hact := hk_endpoints_act k.1 (hgs k.1 k.2)
            ((⟨((circuitEdges L d).get k.1).1, hact.1⟩ : V_act),
             (⟨((circuitEdges L d).get k.1).2, hact.2⟩ : V_act),
              U_G ⟨k.1, hgs k.1 k.2⟩))
            (fun y => ψ (merge y x_aux)) x_act =
          applyGateList (gs.attach.map fun (k : {x // x ∈ gs}) =>
            (((circuitEdges L d).get k.1).1, ((circuitEdges L d).get k.1).2, U_G ⟨k.1, hgs k.1 k.2⟩))
            ψ (merge x_act x_aux) := by
        intro gs
        induction gs with
        | nil => intro _ _ _ _; rfl
        | cons k ks ih =>
          intro hgs ψ x_act x_aux
          have hkG : k ∈ G_all := hgs k List.mem_cons_self
          have hksG : ∀ k' ∈ ks, k' ∈ G_all := fun k' hk' => hgs k' (List.mem_cons_of_mem k hk')
          have hact := hk_endpoints_act k hkG
          have hne_e := (circuitEdges_proper (List.get_mem _ k)).1
          have hne_e' : (⟨((circuitEdges L d).get k).1, hact.1⟩ : V_act) ≠
              ⟨((circuitEdges L d).get k).2, hact.2⟩ := fun h => hne_e (congrArg Subtype.val h)
          have hone : ∀ y_act,
              applyGate (⟨((circuitEdges L d).get k).1, hact.1⟩, ⟨((circuitEdges L d).get k).2, hact.2⟩)
                (U_G ⟨k, hkG⟩) (fun y => ψ (merge y x_aux)) y_act =
              applyGate ((circuitEdges L d).get k) (U_G ⟨k, hkG⟩) ψ (merge y_act x_aux) := fun y_act => by
            unfold applyGate
            simp only [merge, hact.1, hact.2, ↓reduceDIte]
            apply sum_congr rfl; intro ab _
            congr 2
            funext v
            have hact1 : (circuitEdges L d)[k.1].1 ∈ V_act_set := hact.1
            have hact2 : (circuitEdges L d)[k.1].2 ∈ V_act_set := hact.2
            have hne1 : (circuitEdges L d)[k.1].1 ≠ (circuitEdges L d)[k.1].2 := hne_e
            simp only [List.get_eq_getElem]
            by_cases h1 : v = (circuitEdges L d)[k.1].1
            · subst h1; simp [Function.update, merge, hact1, hne1, hne_e']
            · by_cases h2 : v = (circuitEdges L d)[k.1].2
              · subst h2
                have hne21 : (⟨(circuitEdges L d)[k.1].2, hact2⟩ : V_act) ≠ ⟨(circuitEdges L d)[k.1].1, hact1⟩ :=
                  fun h => h1 (congrArg Subtype.val h)
                simp [Function.update, merge, h1, hact2, hne21]
              · by_cases hv : v ∈ V_act_set
                · have h1' : (⟨v, hv⟩ : V_act) ≠ ⟨(circuitEdges L d)[k.1].1, hact1⟩ :=
                    fun h => h1 (congrArg Subtype.val h)
                  have h2' : (⟨v, hv⟩ : V_act) ≠ ⟨(circuitEdges L d)[k.1].2, hact2⟩ :=
                    fun h => h2 (congrArg Subtype.val h)
                  simp [Function.update, merge, h1, h2, hv, h1', h2']
                · simp [Function.update, merge, h1, h2, hv]
          have hcons_l : (k :: ks).attach.map (fun (j : {x // x ∈ k :: ks}) =>
              have ha := hk_endpoints_act j.1 (hgs j.1 j.2)
              ((⟨((circuitEdges L d).get j.1).1, ha.1⟩ : V_act),
               (⟨((circuitEdges L d).get j.1).2, ha.2⟩ : V_act),
                U_G ⟨j.1, hgs j.1 j.2⟩)) =
              ((⟨((circuitEdges L d).get k).1, hact.1⟩ : V_act),
               (⟨((circuitEdges L d).get k).2, hact.2⟩ : V_act), U_G ⟨k, hkG⟩) ::
              ks.attach.map (fun (j : {x // x ∈ ks}) =>
                have ha := hk_endpoints_act j.1 (hksG j.1 j.2)
                ((⟨((circuitEdges L d).get j.1).1, ha.1⟩ : V_act),
                 (⟨((circuitEdges L d).get j.1).2, ha.2⟩ : V_act),
                  U_G ⟨j.1, hksG j.1 j.2⟩)) := by
            simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
          have hcons_r : (k :: ks).attach.map (fun (j : {x // x ∈ k :: ks}) =>
              (((circuitEdges L d).get j.1).1, ((circuitEdges L d).get j.1).2, U_G ⟨j.1, hgs j.1 j.2⟩)) =
              (((circuitEdges L d).get k).1, ((circuitEdges L d).get k).2, U_G ⟨k, hkG⟩) ::
              ks.attach.map (fun (j : {x // x ∈ ks}) =>
                (((circuitEdges L d).get j.1).1, ((circuitEdges L d).get j.1).2, U_G ⟨j.1, hksG j.1 j.2⟩)) := by
            simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
          rw [hcons_l, hcons_r]
          change applyGateList _ (applyGate _ _ _) x_act = applyGateList _ (applyGate _ _ _) (merge x_act x_aux)
          have hfun : applyGate (⟨((circuitEdges L d).get k).1, hact.1⟩, ⟨((circuitEdges L d).get k).2, hact.2⟩)
              (U_G ⟨k, hkG⟩) (fun y => ψ (merge y x_aux)) =
              fun y => applyGate ((circuitEdges L d).get k) (U_G ⟨k, hkG⟩) ψ (merge y x_aux) :=
            funext hone
          rw [hfun]
          exact ih hksG _ x_act x_aux
      funext x_act x_aux
      have hlist_match : ((List.finRange gList_act.length).map fun j =>
          ((gList_act.get j).1, (gList_act.get j).2, U_G (eG.symm j))) =
          gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
            have hact := hk_endpoints_act k.1 ((hg_mem_iff k.1).mp k.2)
            ((⟨((circuitEdges L d).get k.1).1, hact.1⟩ : V_act),
             (⟨((circuitEdges L d).get k.1).2, hact.2⟩ : V_act),
              U_G ⟨k.1, (hg_mem_iff k.1).mp k.2⟩) := by
        refine List.ext_getElem (by simp [hgList_act_len]) fun idx h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_attach, List.get_eq_getElem,
          gList_act, eG, Equiv.symm_symm, Equiv.ofBijective_apply, fG]
        rfl
      unfold applyPrefixAux applyGateListAux
      rw [hlist_match]
      exact hstep gList_all (fun k hk => (hg_mem_iff k).mp hk) (ψ_cond ξ) x_act x_aux
    have hint_eq : ∀ U_G : ↥G_all → Gate EdgeSpace,
        ((innerState (applyG U_G (ψ_cond ξ))
          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2 =
        (form (reduced (applyPrefixAux gList_act gList_act.length le_rfl
          (fun idx => U_G (eG.symm idx)) (ψ_act ξ)) (z_act (splitS S).1)) (wordZ (splitS S).2)).re ^ 2 := by
      intro U_G
      rw [hst_eq U_G]
      let d_id_out : Finset {x : Site L // x ∉ V_act_set} :=
        (splitS S).1.image fun w => ⟨w.1, w.2.2⟩
      have hz_eq : z_act (splitS S).1 = fun x_aux =>
          ∏ v ∈ d_id_out, if x_aux v = 1 then (-1 : ℝ) else 1 := by
        funext x_aux
        dsimp only [z_act, d_id_out]
        symm
        exact Finset.prod_image (f := fun v : {x : Site L // x ∉ V_act_set} =>
            if x_aux v = 1 then (-1 : ℝ) else 1)
          fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∉ V_act_set} → Site L) h)
      have hS_full_eq : ((splitS S).2.image Subtype.val) ∪ (d_id_out.image Subtype.val) =
          S.image Subtype.val := by
        ext x
        simp only [d_id_out, splitS, mem_union, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨v, ⟨a, ha, hav⟩, hvx⟩ | ⟨w, ⟨u, hu, huw⟩, hwx⟩)
          · exact ⟨a, ha, hav.trans hvx⟩
          · exact ⟨⟨u.1, u.2.1⟩, hu, (congrArg Subtype.val huw).trans hwx⟩
        · rintro ⟨a, ha, rfl⟩
          by_cases hv : a.1 ∈ V_act_set
          · exact Or.inl ⟨⟨a.1, hv⟩, ⟨a, ha, rfl⟩, rfl⟩
          · exact Or.inr ⟨⟨a.1, hv⟩, ⟨⟨a.1, a.2, hv⟩, ha, rfl⟩, rfl⟩
      rw [hz_eq, form_reduced_wordZ_eq_innerState V_act_set (applyG U_G (ψ_cond ξ)) (splitS S).2 d_id_out,
        hS_full_eq]
    simp_rw [hint_eq]
    have hmeas_U : Measurable (fun U : Fin gList_act.length → Gate EdgeSpace =>
        (form (reduced (applyPrefixAux gList_act gList_act.length le_rfl U (ψ_act ξ))
          (z_act (splitS S).1)) (wordZ (splitS S).2)).re ^ 2) := by
      have hst_m : ∀ x a, Measurable (fun U : Fin gList_act.length → Gate EdgeSpace =>
          applyPrefixAux gList_act gList_act.length le_rfl U (ψ_act ξ) x a) := by
        suffices ∀ (js : List (Fin gList_act.length)) (x : Config V_act) (a : A_aux),
            Measurable (fun U : Fin gList_act.length → Gate EdgeSpace =>
              applyGateList (js.map fun j => ((gList_act.get j).1, (gList_act.get j).2, U j))
                (fun y => ψ_act ξ y a) x) by
          intro x a; exact this (List.finRange gList_act.length) x a
        intro js
        induction js using List.reverseRecOn with
        | nil => intro x a; exact measurable_const
        | append_singleton js j ih =>
          intro x a
          have hfold : ∀ U : Fin gList_act.length → Gate EdgeSpace,
              applyGateList ((js ++ [j]).map fun i => ((gList_act.get i).1, (gList_act.get i).2, U i))
                (fun y => ψ_act ξ y a) x =
              applyGate (gList_act.get j) (U j)
                (applyGateList (js.map fun i => ((gList_act.get i).1, (gList_act.get i).2, U i))
                  (fun y => ψ_act ξ y a)) x := fun U => by
            simp [applyGateList, List.map_append, List.foldl_append]
          simp_rw [hfold]; unfold applyGate
          have hmeas_g : ∀ (j : Fin gList_act.length) (a b : EdgeSpace),
              Measurable (fun U : Fin gList_act.length → Gate EdgeSpace => (U j).1 a b) := fun j a b => by
            have hc : Continuous (fun U : Fin gList_act.length → Gate EdgeSpace => (U j).1 a b) :=
              (continuous_apply b).comp ((continuous_apply a).comp
                (continuous_subtype_val.comp (continuous_apply j)))
            exact hc.measurable
          exact Finset.measurable_sum _ fun c _ => (hmeas_g j _ c).mul (ih _ a)
      unfold form reduced
      exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
        Finset.measurable_sum _ fun y _ =>
          (Finset.measurable_sum _ fun a _ =>
            ((Complex.continuous_conj.measurable.comp (hst_m x a)).mul (hst_m y a)).mul measurable_const).mul
            measurable_const)).pow_const 2
    exact mp_integral_comp hmpG hmeas_U

/-- **Concrete `StrictLayerInput` Assembly Across `r` Separated Rectangles (SM Sec. II):** -/
theorem concrete_layer_input {L d r : ℕ}
    (M_sites : Finset (Site L))
    (r0 r1 c0 c1 : Fin r → ℕ)
    (A_cells : Fin r → Finset Point)
    (hd16 : 16 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (hscale : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (hrect_ok : ∀ i : Fin r,
      r0 i ≤ r1 i ∧ c0 i ≤ c1 i ∧
      r1 i < N_of_Ld L d * K_of_d d ∧ c1 i < N_of_Ld L d * K_of_d d ∧
      A_cells i ⊆ Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i) ∧
      (physRect L d (r0 i) (r1 i) (c0 i) (c1 i)).card ≤ (120 * d * K_of_d d) ^ 2 ∧
      (A_cells i).card ≤ 18 * d ∧
      (A_cells i).card ≤ 2 * ((Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i)) \ A_cells i).card ∧
      2 * (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card ≤
        (A_cells i).card ∧
      (idleBound (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d)
          (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card d : ℝ) * log 2 +
        forwardCostBound (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d)
          (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card d +
        2 * lossOfD d ≤ swapPenalty (d / 8) (A_cells i).card)
    (hsep : ∀ i j : Fin r, i ≠ j →
      ∀ x ∈ physRect L d (r0 i) (r1 i) (c0 i) (c1 i),
      ∀ y ∈ physRect L d (r0 j) (r1 j) (c0 j) (c1 j), 2 * d < gridDist x y)
    {Ξ : Type} [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ_cond : Ξ → State (Site L))
    (hψ_norm : ∀ ξ, normSqState (ψ_cond ξ) = 1)
    (hψ_meas : ∀ x, Measurable (fun ξ => ψ_cond ξ x)) :
    let V_rect : Fin r → Finset (Site L) := fun i => physRect L d (r0 i) (r1 i) (c0 i) (c1 i)
    let A_star : Fin r → Finset (Site L) := fun i => (A_cells i).biUnion (cellSites L d)
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let keep_in : Finset {x : Site L // x ∈ A_kept} → Prop := fun S =>
      ∀ i : Fin r, ∀ u ∈ A_cells i, ∃ a ∈ S, cellOf L d a.1 = u
    let G_all : Finset (Fin (circuitEdges L d).length) :=
      univ.filter fun k => ∃ i : Fin r,
        inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
          (gateLayer L d k) ((circuitEdges L d).get k)
    let gList_all : List (Fin (circuitEdges L d).length) :=
      (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (circuitEdges L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    StrictLayerInput r (lossOfD d)
      (∑ S ∈ univ.filter keep_in,
        ∫ ξ, (∫ U_G,
          ((innerState (applyG U_G (ψ_cond ξ))
            (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
          ∂circuitHaar ↥G_all) ∂μ₀) := by
  intro V_rect A_star A_kept keep_in G_all gList_all applyG
  have hdisj_V : ∀ i j : Fin r, i ≠ j → Disjoint (V_rect i) (V_rect j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hgt := hsep i j hij x hx1 x hx2
    rw [gridDist_self] at hgt; omega
  let V_union : Finset (Site L) := univ.biUnion V_rect
  have hA_sub_V : ∀ i, A_star i ⊆ V_rect i := fun i => by
    dsimp only [A_star, V_rect]; rw [physRect_eq_biUnion_cells (by omega) hN]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (hrect_ok i).2.2.2.2.1
  have hAk_sub_V : A_kept ⊆ V_union := fun x hx => by
    rcases mem_biUnion.mp (mem_inter.mp hx).1 with ⟨i, _, hi⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, hA_sub_V i hi⟩
  -- Define the active sites `V_act_set ⊆ V_union` and per-rectangle idle sets `J_i = V_rect i \ V_act_set`!
  let V_act_set : Finset (Site L) := V_union.filter fun x =>
    ∃ k ∈ G_all, ((circuitEdges L d).get k).1 = x ∨ ((circuitEdges L d).get k).2 = x
  have hV_act_sub : V_act_set ⊆ V_union := filter_subset _ _
  let J_i : Fin r → Finset (Site L) := fun i => V_rect i \ V_act_set
  have hJ_card : ∀ i : Fin r, (J_i i).card ≤
      idleBound (A_cells i ∩ artificialCells (N_of_Ld L d * K_of_d d)
        (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i))).card d := fun i => by
    set M := N_of_Ld L d * K_of_d d
    set x0 := axisStart L M (r0 i); set x1 := axisStart L M (r1 i + 1) - 1
    set y0 := axisStart L M (c0 i); set y1 := axisStart L M (c1 i + 1) - 1
    have hK : 1 ≤ K_of_d d := K_of_d_pos (by omega)
    have hM : 0 < M := Nat.mul_pos hN hK
    have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hN
    have hr_ok := hrect_ok i
    have hV_box : V_rect i = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hN
    have hx1_gt : x0 + 1 ≤ x1 := by
      have hg := axisStart_gap_ge (L := L) (M := M) (show r0 i ≤ r1 i + 1 by omega)
      have hm : 1 * (L / M) ≤ (r1 i + 1 - r0 i) * (L / M) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [x0, x1]; omega
    have hy1_gt : y0 + 1 ≤ y1 := by
      have hg := axisStart_gap_ge (L := L) (M := M) (show c0 i ≤ c1 i + 1 by omega)
      have hm : 1 * (L / M) ≤ (c1 i + 1 - c0 i) * (L / M) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [y0, y1]; omega
    have hx1L : x1 < L := by
      have hm := (axisStart_mono (L := L) (M := M) (show r1 i + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
      have hp : 1 ≤ axisStart L M (r1 i + 1) := by rw [axisStart_step]; omega
      dsimp only [x1]; omega
    have hy1L : y1 < L := by
      have hm := (axisStart_mono (L := L) (M := M) (show c1 i + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
      have hp : 1 ≤ axisStart L M (c1 i + 1) := by rw [axisStart_step]; omega
      dsimp only [y1]; omega
    obtain ⟨Is, hIs_card, hP_eq, hI_side, hI_lt⟩ :=
      Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d) hN hr_ok.1 hr_ok.2.1 hr_ok.2.2.1 hr_ok.2.2.2.1
        (A_cells i) hr_ok.2.2.2.2.1
    have hbd := idle_wires_card_le (by omega : 4 ≤ d) hx1_gt hy1_gt hx1L hy1L
      (Pstar (V_rect i) (A_star i) d) Is hIs_card hP_eq hI_side hI_lt
    refine (card_le_card ?_).trans hbd
    intro x hxJ
    have ⟨hxV, hx_not⟩ := mem_sdiff.mp hxJ
    simp only [mem_filter]
    refine ⟨hV_box ▸ hxV, fun ℓ hℓ e he hG => ?_⟩
    have hmem : (ℓ, e) ∈ circuitLayerEdges L d := by
      unfold circuitLayerEdges
      exact List.mem_flatMap.mpr ⟨ℓ, List.mem_range.mpr hℓ, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨idx, hidx⟩ := List.get_of_mem hmem
    let k : Fin (circuitEdges L d).length := ⟨idx.1, (circuitLayerEdges_length L d) ▸ idx.2⟩
    have hget := circuitLayerEdges_get_eq L d k
    have hidx_eq : (⟨k.1, (circuitLayerEdges_length L d).symm ▸ k.2⟩ : Fin (circuitLayerEdges L d).length) = idx :=
      Fin.ext rfl
    rw [hidx_eq, hidx] at hget
    have hkl : gateLayer L d k = ℓ := (Prod.mk.inj hget).1.symm
    have hke : (circuitEdges L d).get k = e := (Prod.mk.inj hget).2.symm
    have hkG : k ∈ G_all := mem_filter.mpr ⟨mem_univ k, i, by
      rw [hkl, hke]; exact hV_box.symm ▸ hG⟩
    constructor <;> intro hxeq <;> apply hx_not <;>
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hxV⟩, k, hkG, ?_⟩
    · exact Or.inl ((congrArg Prod.fst hke).trans hxeq.symm)
    · exact Or.inr ((congrArg Prod.snd hke).trans hxeq.symm)
  -- Active register `V_act`, auxiliary register `A_aux`, idle subset index `D`!
  let V_act := {x : Site L // x ∈ V_act_set}
  let A_aux := Config {x : Site L // x ∉ V_act_set}
  let D := Finset {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set}
  let merge : Config V_act → A_aux → Config (Site L) := fun x_act x_aux v =>
    if hv : v ∈ V_act_set then x_act ⟨v, hv⟩ else x_aux ⟨v, hv⟩
  let ψ_act : Ξ → Config V_act → A_aux → ℂ := fun ξ x_act x_aux => ψ_cond ξ (merge x_act x_aux)
  have hψ_act_norm : ∀ ξ, ∑ x_act, ∑ x_aux, ‖ψ_act ξ x_act x_aux‖ ^ 2 = 1 := fun ξ => by
    rw [← Fintype.sum_prod_type']
    let eqv : (Config V_act × A_aux) ≃ Config (Site L) := {
      toFun := fun p => merge p.1 p.2
      invFun := fun x => (fun v => x v.1, fun w => x w.1)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun v => by simp [merge, v.2]) (funext fun w => by simp [merge, w.2])
      right_inv := fun x => funext fun v => by by_cases hv : v ∈ V_act_set <;> simp [merge, hv]
    }
    change ∑ p : Config V_act × A_aux, ‖ψ_cond ξ (eqv p)‖ ^ 2 = 1
    rw [Equiv.sum_comp eqv (fun x => ‖ψ_cond ξ x‖ ^ 2)]
    exact hψ_norm ξ
  have hψ_act_meas : ∀ x_act x_aux, Measurable (fun ξ => ψ_act ξ x_act x_aux) := fun x_act x_aux =>
    hψ_meas (merge x_act x_aux)
  let z_act : D → A_aux → ℝ := fun d_id x_aux =>
    ∏ v ∈ d_id, if x_aux ⟨v.1, v.2.2⟩ = 1 then (-1 : ℝ) else 1
  have hz_act : ∀ d_id x_aux, |z_act d_id x_aux| ≤ 1 := fun d_id x_aux => by
    unfold z_act; rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun v _ => by split_ifs <;> norm_num
  -- Active gate list `gList_act : List (V_act × V_act)` in forward order, and reversed Heisenberg edges `e_act`!
  have hk_endpoints_act : ∀ k ∈ G_all,
      ((circuitEdges L d).get k).1 ∈ V_act_set ∧ ((circuitEdges L d).get k).2 ∈ V_act_set := fun k hk => by
    rcases (mem_filter.mp hk).2 with ⟨i, hGi⟩
    exact ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hGi.1⟩, k, hk, Or.inl rfl⟩,
           mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hGi.2.1⟩, k, hk, Or.inr rfl⟩⟩
  let gList_act : List (V_act × V_act) :=
    gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
      have hk : k.1 ∈ G_all := by simpa [gList_all] using (List.mem_filter.mp k.2).2
      have hact := hk_endpoints_act k.1 hk
      (⟨((circuitEdges L d).get k.1).1, hact.1⟩, ⟨((circuitEdges L d).get k.1).2, hact.2⟩)
  have hgList_act_len : gList_act.length = gList_all.length := by
    simp [gList_act]
  have hgList_act_prop : ∀ e ∈ gList_act, e.1 ≠ e.2 := by
    intro e he
    simp only [gList_act, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨k, _, rfl⟩
    intro heq
    exact (circuitEdges_proper (List.get_mem _ k)).1 (congrArg Subtype.val heq)
  have hgList_act_touch : ∀ v : V_act, (touchingIndices gList_act v).Nonempty := fun v => by
    have ⟨_, k, hkG, hktouch⟩ := mem_filter.mp v.2
    have hk_mem : k ∈ gList_all := List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hkG⟩
    obtain ⟨idx, hidx⟩ := List.get_of_mem hk_mem
    refine ⟨⟨idx.1, hgList_act_len.symm ▸ idx.2⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hget : gList_act.get ⟨idx.1, hgList_act_len.symm ▸ idx.2⟩ =
        (⟨((circuitEdges L d).get k).1, (hk_endpoints_act k hkG).1⟩,
         ⟨((circuitEdges L d).get k).2, (hk_endpoints_act k hkG).2⟩) := by
      simp only [gList_act, List.get_eq_getElem, List.getElem_map, List.getElem_attach]
      apply Prod.ext
      · apply Subtype.ext; exact congrArg (fun x => ((circuitEdges L d).get x).1) hidx
      · apply Subtype.ext; exact congrArg (fun x => ((circuitEdges L d).get x).2) hidx
    rw [hget]
    rcases hktouch with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let t : ℕ := gList_act.length
  let tag_act : V_act → Fin r := fun v => (mem_biUnion.mp (hV_act_sub v.2)).choose
  have htag_act_mem : ∀ v : V_act, v.1 ∈ V_rect (tag_act v) := fun v =>
    (mem_biUnion.mp (hV_act_sub v.2)).choose_spec.2
  have htag_act_eq : ∀ (v : V_act) (i : Fin r), v.1 ∈ V_rect i → tag_act v = i := fun v i hv =>
    Classical.byContradiction fun hne => Finset.disjoint_left.mp (hdisj_V _ _ hne) (htag_act_mem v) hv
  -- Handle `r = 0` cleanly upfront so `r ≥ 1` gives `V_act` nonempty!
  by_cases hr0 : r = 0
  · subst hr0
    refine StrictLayerInput.empty rfl ?_
    -- When `r = 0`, `A_kept = ∅`, so `univ.filter keep_in ⊆ {∅}` (at most 1 term `≤ 1`)!
    have hA_emp : A_kept = ∅ := by simp [A_kept]
    have hcard_le : (univ.filter keep_in).card ≤ 1 := by
      have hsub : univ.filter keep_in ⊆ {∅} := fun S _ => by
        rw [mem_singleton]; ext x; exact absurd x.2 (Finset.eq_empty_iff_forall_not_mem.mp hA_emp x.1)
      exact (card_le_card hsub).trans (by simp)
    calc ∑ S ∈ univ.filter keep_in,
          ∫ ξ, (∫ U_G, ((innerState (applyG U_G (ψ_cond ξ))
            (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2 ∂circuitHaar ↥G_all) ∂μ₀
        ≤ ∑ _S ∈ univ.filter keep_in, (1 : ℝ) := sum_le_sum fun S _ => by
          calc ∫ ξ, (∫ U_G, ((innerState (applyG U_G (ψ_cond ξ))
                  (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2 ∂circuitHaar ↥G_all) ∂μ₀
              ≤ ∫ _ξ, (1 : ℝ) ∂μ₀ := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
                  integral_nonneg fun _ => sq_nonneg _) (integrable_const 1)
                  (Filter.Eventually.of_forall fun ξ => ?_)
                calc ∫ U_G, ((innerState (applyG U_G (ψ_cond ξ))
                        (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2 ∂circuitHaar ↥G_all
                    ≤ ∫ _U_G, (1 : ℝ) ∂circuitHaar ↥G_all := by
                      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                        (integrable_const 1) (Filter.Eventually.of_forall fun U_G => ?_)
                      have hnormG : normSqState (applyG U_G (ψ_cond ξ)) = 1 := by
                        unfold applyG; rw [applyGateList_normSq _ _ (ψ_cond ξ), hψ_norm ξ]
                        intro g hg; simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
                        rcases hg with ⟨k, _, rfl⟩; exact (circuitEdges_proper (List.get_mem _ k)).1
                      have hre_le : |(innerState (applyG U_G (ψ_cond ξ))
                          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re| ≤ 1 := by
                        set φ := applyG U_G (ψ_cond ξ)
                        have hre_eq : (innerState φ (applyZ (S.image Subtype.val) φ)).re =
                            ∑ x : Config (Site L),
                              (∏ v ∈ S.image Subtype.val, if x v = 1 then (-1 : ℝ) else 1) * ‖φ x‖ ^ 2 := by
                          unfold innerState applyZ; rw [Complex.re_sum]
                          refine sum_congr rfl fun x _ => ?_
                          have hmul : star (φ x) * ((((∏ v ∈ S.image Subtype.val,
                              if x v = 1 then (-1 : ℝ) else 1) : ℝ) : ℂ) * φ x) =
                              (((∏ v ∈ S.image Subtype.val, if x v = 1 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
                              (star (φ x) * φ x) := by ring
                          rw [hmul, RCLike.star_def, Complex.conj_mul', Complex.mul_re,
                            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                          norm_cast
                        rw [hre_eq]
                        calc |∑ x : Config (Site L),
                                (∏ v ∈ S.image Subtype.val, if x v = 1 then (-1 : ℝ) else 1) * ‖φ x‖ ^ 2|
                            ≤ ∑ x : Config (Site L),
                                |(∏ v ∈ S.image Subtype.val, if x v = 1 then (-1 : ℝ) else 1) * ‖φ x‖ ^ 2| :=
                              Finset.abs_sum_le_sum_abs _ _
                          _ ≤ ∑ x : Config (Site L), ‖φ x‖ ^ 2 := sum_le_sum fun x _ => by
                              rw [abs_mul, abs_of_nonneg (sq_nonneg ‖φ x‖), Finset.abs_prod]
                              have h1 : (∏ v ∈ S.image Subtype.val, |if x v = 1 then (-1 : ℝ) else 1|) ≤ 1 :=
                                Finset.prod_le_one (fun _ _ => abs_nonneg _) fun v _ => by split_ifs <;> norm_num
                              nlinarith [sq_nonneg ‖φ x‖]
                          _ = 1 := hnormG
                      exact (sq_le_one_iff_abs_le_one _).mpr hre_le
                  _ = 1 := by simp
            _ = 1 := by simp
      _ = ((univ.filter keep_in).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard_le
  · -- Now `0 < r`! And every rectangle `i = ⟨0, _⟩` has a non-artificial occupied cell (since `2 b ≤ k` and `k ≥ 1`?
    -- Wait: even if `k = 0`, `A_cells 0` could be empty, OR `r > 0` has `r0 0 ≤ r1 0`, so `V_rect 0` has width ≥ 20 d ≥ 320,
    -- which ALWAYS has an interior gate in `G_all` — OR even simpler: if `IsEmpty V_act`, then `G_all = ∅` and
    -- `family` can only contain `∅`!)
    -- Actually, if `V_act` is empty, then `A_cells 0` has NO non-artificial cell (`2 b ≤ k` + `b = k` ⇒ `k = 0`),
    -- and wait: in `concrete_box_schedule`, `V_rect 0` has size `≥ 20 d × 20 d`, and if `b = 0` then `P_star = ∅`,
    -- so EVERY gate inside `V_rect 0` is in `G_all`, hence `V_act` is ALWAYS nonempty when `0 < r`!
    -- Even better: just show `V_act` is nonempty directly when `0 < r`!
    have hV_act_ne : Nonempty V_act := by
      let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
      have hr_ok := hrect_ok i0
      by_cases hnonart : (A_cells i0 \ artificialCells (N_of_Ld L d * K_of_d d)
          (Icc (r0 i0) (r1 i0) ×ˢ Icc (c0 i0) (c1 i0))).Nonempty
      · obtain ⟨u, hu⟩ := hnonart
        have ⟨huA, hu_na⟩ := mem_sdiff.mp hu
        have huV := hr_ok.2.2.2.2.1 huA
        have hM : 0 < N_of_Ld L d * K_of_d d := Nat.mul_pos hN (K_of_d_pos (by omega))
        have hwb := cell_width_bounds (by omega : 1 ≤ d) hN
        have hux_lt : axisStart L (N_of_Ld L d * K_of_d d) u.1 < L := by
          have hle := (axisStart_mono (L := L) (M := N_of_Ld L d * K_of_d d)
            (show u.1 + 1 ≤ N_of_Ld L d * K_of_d d by have := (mem_Icc.mp (mem_product.mp huV).1).2; omega)).trans_eq
            (axisStart_end hM)
          have hst := axisStart_step (L := L) (M := N_of_Ld L d * K_of_d d) (j := u.1)
          omega
        have huy_lt : axisStart L (N_of_Ld L d * K_of_d d) u.2 < L := by
          have hle := (axisStart_mono (L := L) (M := N_of_Ld L d * K_of_d d)
            (show u.2 + 1 ≤ N_of_Ld L d * K_of_d d by have := (mem_Icc.mp (mem_product.mp huV).2).2; omega)).trans_eq
            (axisStart_end hM)
          have hst := axisStart_step (L := L) (M := N_of_Ld L d * K_of_d d) (j := u.2)
          omega
        let x0 : Site L := (⟨axisStart L (N_of_Ld L d * K_of_d d) u.1, hux_lt⟩,
          ⟨axisStart L (N_of_Ld L d * K_of_d d) u.2, huy_lt⟩)
        have hx0_cell : x0 ∈ cellSites L d u := by
          rw [cellSites_eq_boxSites (by omega) hN u]
          have hst1 := axisStart_step (L := L) (M := N_of_Ld L d * K_of_d d) (j := u.1)
          have hst2 := axisStart_step (L := L) (M := N_of_Ld L d * K_of_d d) (j := u.2)
          exact mem_filter.mpr ⟨mem_univ _, by dsimp only [x0]; omega⟩
        obtain ⟨k, hkG, hktouch⟩ := non_artificial_cell_touched (by omega) hN hr_ok.1 hr_ok.2.1
          hr_ok.2.2.1 hr_ok.2.2.2.1 (A_star i0) huV hu_na hx0_cell
        have hx0V : x0 ∈ V_rect i0 := by
          dsimp only [V_rect]; rw [physRect_eq_biUnion_cells (by omega) hN]
          exact mem_biUnion.mpr ⟨u, huV, hx0_cell⟩
        exact ⟨⟨x0, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i0, mem_univ i0, hx0V⟩, k,
          mem_filter.mpr ⟨mem_univ k, i0, hkG⟩, hktouch⟩⟩⟩
      · -- If `A_cells i0 \ artificialCells = ∅`, then since `2 * (A_cells i0 ∩ art).card ≤ (A_cells i0).card`,
        -- we must have `A_cells i0 = ∅`, hence `A_star i0 = ∅`, hence `Pstar = ∅`!
        have hA0_emp : A_cells i0 = ∅ := by
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnonart
          have heq : A_cells i0 ∩ artificialCells (N_of_Ld L d * K_of_d d)
              (Icc (r0 i0) (r1 i0) ×ˢ Icc (c0 i0) (c1 i0)) = A_cells i0 := inter_eq_left.mpr hnonart
          have h2b := hr_ok.2.2.2.2.2.2.2.2.1
          rw [heq] at h2b
          exact Finset.card_eq_zero.mp (by omega)
        have hP0_emp : Pstar (V_rect i0) (A_star i0) d = ∅ := by
          simp [Pstar, A_star, hA0_emp]
        -- Any internal edge in `V_rect i0` (width ≥ 20 d ≥ 320) is covered in the last 4 layers!
        set M := N_of_Ld L d * K_of_d d
        set rx0 := axisStart L M (r0 i0); set rx1 := axisStart L M (r1 i0 + 1) - 1
        set ry0 := axisStart L M (c0 i0); set ry1 := axisStart L M (c1 i0 + 1) - 1
        have hM : 0 < M := Nat.mul_pos hN (K_of_d_pos (by omega))
        have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hN
        have hV_box : V_rect i0 = boxSites L rx0 rx1 ry0 ry1 := physRect_eq_boxSites (by omega) hN
        have hrx1L : rx1 < L := by
          have hm := (axisStart_mono (L := L) (M := M) (show r1 i0 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
          have hp : 1 ≤ axisStart L M (r1 i0 + 1) := by rw [axisStart_step]; omega
          dsimp only [rx1]; omega
        have hry1L : ry1 < L := by
          have hm := (axisStart_mono (L := L) (M := M) (show c1 i0 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
          have hp : 1 ≤ axisStart L M (c1 i0 + 1) := by rw [axisStart_step]; omega
          dsimp only [ry1]; omega
        have hrx_gap : rx0 + 1 ≤ rx1 := by
          have hg := axisStart_gap_ge (L := L) (M := M) (show r0 i0 ≤ r1 i0 + 1 by omega)
          have hm : 1 * (L / M) ≤ (r1 i0 + 1 - r0 i0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [rx0, rx1]; omega
        have hry_gap : ry0 ≤ ry1 := by
          have hg := axisStart_gap_ge (L := L) (M := M) (show c0 i0 ≤ c1 i0 + 1 by omega)
          have hm : 1 * (L / M) ≤ (c1 i0 + 1 - c0 i0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [ry0, ry1]; omega
        let xa : Site L := (⟨rx0, by omega⟩, ⟨ry0, by omega⟩)
        let xb : Site L := (⟨rx0 + 1, by omega⟩, ⟨ry0, by omega⟩)
        have hxaV : xa ∈ V_rect i0 := hV_box.symm ▸ mem_filter.mpr ⟨mem_univ _, by dsimp only [xa]; omega⟩
        have hxbV : xb ∈ V_rect i0 := hV_box.symm ▸ mem_filter.mpr ⟨mem_univ _, by dsimp only [xb]; omega⟩
        have hdist : gridDist xa xb = 1 := by
          rw [gridDist_eq_natDist]; unfold natDist; dsimp only [xa, xb]; omega
        obtain ⟨m4, hm4⟩ := four_layers_cover_internal_edge (d - 4) hdist
        let ℓ := (d - 4) + m4.1
        have hℓ : ℓ < d := by dsimp only [ℓ]; omega
        have hget_k : ∀ e ∈ matchingEdges L ⟨ℓ % 4, Nat.mod_lt ℓ (by decide)⟩,
            ∃ k : Fin (circuitEdges L d).length, gateLayer L d k = ℓ ∧ (circuitEdges L d).get k = e := fun e he => by
          have hmem : (ℓ, e) ∈ circuitLayerEdges L d := by
            unfold circuitLayerEdges
            exact List.mem_flatMap.mpr ⟨ℓ, List.mem_range.mpr hℓ, List.mem_map.mpr ⟨e, he, rfl⟩⟩
          obtain ⟨idx, hidx⟩ := List.get_of_mem hmem
          let k : Fin (circuitEdges L d).length := ⟨idx.1, (circuitLayerEdges_length L d) ▸ idx.2⟩
          have hget := circuitLayerEdges_get_eq L d k
          have hidx_eq : (⟨k.1, (circuitLayerEdges_length L d).symm ▸ k.2⟩ : Fin (circuitLayerEdges L d).length) = idx :=
            Fin.ext rfl
          rw [hidx_eq, hidx] at hget
          exact ⟨k, (Prod.mk.inj hget).1.symm, (Prod.mk.inj hget).2.symm⟩
        rcases hm4 with he | he
        · obtain ⟨k, hkl, hke⟩ := hget_k (xa, xb) he
          have hkG : k ∈ G_all := mem_filter.mpr ⟨mem_univ k, i0, by
            rw [hkl, hke, hP0_emp]; exact ⟨hxaV, hxbV, fun p hp => absurd hp (not_mem_empty _),
              fun p hp => absurd hp (not_mem_empty _)⟩⟩
          exact ⟨⟨xa, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i0, mem_univ i0, hxaV⟩, k, hkG, Or.inl (by rw [hke])⟩⟩⟩
        · obtain ⟨k, hkl, hke⟩ := hget_k (xb, xa) he
          have hkG : k ∈ G_all := mem_filter.mpr ⟨mem_univ k, i0, by
            rw [hkl, hke, hP0_emp]; exact ⟨hxbV, hxaV, fun p hp => absurd hp (not_mem_empty _),
              fun p hp => absurd hp (not_mem_empty _)⟩⟩
          exact ⟨⟨xa, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i0, mem_univ i0, hxaV⟩, k, hkG, Or.inr (by rw [hke])⟩⟩⟩
    -- Now `V_act` is nonempty! Define `e_act_fn`, `U_act`, `marks_act`, `family` cleanly!
    let e_act_fn : ℕ → V_act × V_act := fun j =>
      if hj : j < t then gList_act.get ⟨t - 1 - j, by omega⟩
      else (Classical.choice hV_act_ne, Classical.choice hV_act_ne)
    have he_act_val : ∀ j (hj : j < t),
        (e_act_fn j).1.1 = ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).1 ∧
        (e_act_fn j).2.1 = ((circuitEdges L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).2 := by
      intro j hj
      simp only [e_act_fn, hj, ↓reduceDIte, gList_act, List.get_eq_getElem, List.getElem_map, List.getElem_attach]
      have hidx : t - 1 - j = gList_all.length - 1 - j := by dsimp only [t]; rw [hgList_act_len]
      simp [hidx]
    have hproper_act : ∀ j < t, (e_act_fn j).1 ≠ (e_act_fn j).2 := fun j hj => by
      simp only [e_act_fn, hj, ↓reduceDIte]
      exact hgList_act_prop _ (List.get_mem _ _)
    have hinside_act : ∀ j < t, tag_act (e_act_fn j).1 = tag_act (e_act_fn j).2 := fun j hj => by
      obtain ⟨h1, h2⟩ := he_act_val j hj
      have hj' : j < gList_all.length := hgList_act_len ▸ hj
      let k := gList_all.get ⟨gList_all.length - 1 - j, by omega⟩
      have hkG : k ∈ G_all := by
        have hm := List.get_mem gList_all ⟨gList_all.length - 1 - j, by omega⟩
        simpa [gList_all] using (List.mem_filter.mp hm).2
      rcases (mem_filter.mp hkG).2 with ⟨i, hGi⟩
      rw [htag_act_eq _ i (h1.symm ▸ hGi.1), htag_act_eq _ i (h2.symm ▸ hGi.2.1)]
    let U_act : Finset V_act := univ.filter fun v : V_act => v.1 ∈ A_kept
    let marks_act : Fin r → Set (Set V_act) := fun i =>
      {A | ∃ u ∈ A_cells i \ artificialCells (N_of_Ld L d * K_of_d d) (Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i)),
        A = {v : V_act | v.1 ∈ cellSites L d u}}
    have hmarks_tag : ∀ i, ∀ A ∈ marks_act i, ∀ x ∈ A, tag_act x = i := by
      intro i A hA x hx
      rcases hA with ⟨u, hu, rfl⟩
      have huV : u ∈ Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i) := (hrect_ok i).2.2.2.2.1 (mem_sdiff.mp hu).1
      have hxV : x.1 ∈ V_rect i := by
        dsimp only [V_rect]; rw [physRect_eq_biUnion_cells (by omega) hN]
        exact mem_biUnion.mpr ⟨u, huV, hx⟩
      exact htag_act_eq x i hxV
    -- Define `family : D → Finset (Finset V_act)` by splitting `S : Finset A_kept` into `(S_act, d_id)`!
    let combineSD (S_act : Finset V_act) (d_id : D) : Finset {x : Site L // x ∈ A_kept} :=
      univ.filter fun a =>
        (∃ v ∈ S_act, v.1 = a.1) ∨ (∃ w ∈ d_id, w.1 = a.1)
    let family : D → Finset (Finset V_act) := fun d_id =>
      U_act.powerset.filter fun S_act => keep_in (combineSD S_act d_id)
    have hfam_sub : ∀ d_id, ∀ S ∈ family d_id, S ⊆ U_act := fun _ _ hS =>
      mem_powerset.mp (mem_filter.mp hS).1
    have hfam_hits : ∀ d_id, ∀ S ∈ family d_id, hitsAll marks_act S := by
      intro d_id S hS i A hA
      rcases hA with ⟨u, hu, rfl⟩
      have ⟨huA, hu_na⟩ := mem_sdiff.mp hu
      have hkeep := (mem_filter.mp hS).2
      obtain ⟨a, ha_comb, ha_cell⟩ := hkeep i u huA
      have hr_ok := hrect_ok i
      have ha_in_cell : a.1 ∈ cellSites L d u :=
        mem_filter.mpr ⟨mem_univ a.1, ha_cell⟩
      obtain ⟨k, hkG, hktouch⟩ := non_artificial_cell_touched (by omega) hN hr_ok.1 hr_ok.2.1
        hr_ok.2.2.1 hr_ok.2.2.2.1 (A_star i) (hr_ok.2.2.2.2.1 huA) hu_na ha_in_cell
      have ha_act : a.1 ∈ V_act_set :=
        mem_filter.mpr ⟨hAk_sub_V a.2, k, mem_filter.mpr ⟨mem_univ k, i, hkG⟩, hktouch⟩
      rcases (mem_filter.mp ha_comb).2 with ⟨v, hvS, hva⟩ | ⟨w, _, hwa⟩
      · exact ⟨v, by dsimp only [Set.mem_setOf_eq]; rwa [hva], hvS⟩
      · exact absurd (hwa ▸ ha_act) w.2.2
    -- Invoke factored `layer_input_sum_eq`!
    have hsum_eq := layer_input_sum_eq G_all V_act_set A_kept hk_endpoints_act keep_in marks_act
      μ₀ ψ_cond hψ_meas hgList_act_touch hfam_hits
    -- Finally, bound `Fintype.card D ≤ ∏ i, 2 ^ (J_i i).card` and invoke `StrictLayerInput.run`!
    have hD_card : (Fintype.card D : ℝ) ≤ ∏ i : Fin r, (2 : ℝ) ^ (J_i i).card := by
      have hsub_J : (univ.filter fun x : Site L => x ∈ A_kept ∧ x ∉ V_act_set) ⊆ univ.biUnion J_i := by
        intro x hx
        have ⟨hxA, hx_na⟩ := (mem_filter.mp hx).2
        rcases mem_biUnion.mp (hAk_sub_V hxA) with ⟨i, _, hxi⟩
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_sdiff.mpr ⟨hxi, hx_na⟩⟩
      have hcard_le : Fintype.card {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set} ≤ ∑ i : Fin r, (J_i i).card := by
        calc Fintype.card {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set}
            = (univ.filter fun x : Site L => x ∈ A_kept ∧ x ∉ V_act_set).card := by
                rw [Fintype.card_subtype]
          _ ≤ (univ.biUnion J_i).card := card_le_card hsub_J
          _ ≤ ∑ i : Fin r, (J_i i).card := card_biUnion_le
      have hnat : Fintype.card D ≤ 2 ^ (∑ i : Fin r, (J_i i).card) := by
        dsimp only [D]; rw [Fintype.card_finset]
        exact Nat.pow_le_pow_right (by norm_num) hcard_le
      calc (Fintype.card D : ℝ)
          ≤ ((2 ^ (∑ i : Fin r, (J_i i).card) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (2 : ℝ) ^ (∑ i : Fin r, (J_i i).card) := by push_cast; rfl
        _ = ∏ i : Fin r, (2 : ℝ) ^ (J_i i).card := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    have hbox_sched : ∀ i : Fin r, Nonempty (StrictBoxSchedule (J_i i).card
        (∑ h ∈ permitted tag_act (fun j => {e_act_fn j}) t marks_act i,
          localWeight tag_act U_act e_act_fn t i h) (lossOfD d)) := fun i =>
      concrete_active_box_schedule r0 r1 c0 c1 A_cells hd16 hN halpha_pos halpha_le hscale
        hrect_ok hdisj_V V_act_set hV_act_sub
        (fun x hx => by
          simp only [V_act_set, V_union, V_rect, A_star, G_all, mem_filter, mem_univ, true_and, hx])
        U_act
        (fun v hv i hvi => by
          have hvA : v.1 ∈ univ.biUnion A_star := (mem_inter.mp (mem_filter.mp hv).2).1
          rcases mem_biUnion.mp hvA with ⟨j, _, hvj⟩
          have hij : i = j := Classical.byContradiction fun hne =>
            Finset.disjoint_left.mp (hdisj_V i j hne) hvi (hA_sub_V j hvj)
          exact hij ▸ hvj)
        (fun j => (J_i j).card) hJ_card tag_act htag_act_mem e_act_fn t G_all rfl gList_all rfl
        hgList_act_len he_act_val hinside_act marks_act (fun _ => rfl) i
    rw [hsum_eq]
    refine StrictLayerInput.run μ₀ ψ_act hψ_act_norm z_act hz_act
      (fun d_id p => measuredSquare_integrable μ₀ ψ_act hψ_act_norm hψ_act_meas (z_act d_id) (hz_act d_id) p)
      tag_act U_act e_act_fn t hproper_act hinside_act marks_act hmarks_tag family
      (fun d_id => heisAvg μ₀ ψ_act (z_act d_id) gList_act)
      (fun d_id j hj => by
        have hpass := heisAvg_haarPass μ₀ ψ_act hψ_act_norm hψ_act_meas (z_act d_id) (hz_act d_id)
          gList_act hgList_act_prop j hj
        have he_eq : e_act_fn j = gList_act.get ⟨gList_act.length - 1 - j, by omega⟩ := by
          dsimp only [e_act_fn]; rw [dif_pos hj]
        rw [he_eq]; exact hpass)
      (fun d_id p => heisAvg_end μ₀ ψ_act (z_act d_id) gList_act p)
      (fun i => (J_i i).card) hD_card (fun i => Classical.choice (hbox_sched i))

/-! ## 4. Concrete `cellTests`, `StrictLayerEndpoint`, `StrictLayerPattern`, and `StrictLayerBoxes` -/

/-- Exact list of cell occupancy tests on `R_cells` enforcing membership in `A_pat`. -/
def cellTestList (L d : ℕ) (M_sites : Finset (Site L)) (R_cells A_pat : Finset Point) :
    List (Finset {x : Site L // x ∈ M_sites} × Bool) :=
  R_cells.toList.map fun c =>
    (univ.filter fun x : {x : Site L // x ∈ M_sites} => cellOf L d x.1 = c, decide (c ∈ A_pat))

theorem cellTestList_length (L d : ℕ) (M_sites : Finset (Site L)) (R_cells A_pat : Finset Point) :
    (cellTestList L d M_sites R_cells A_pat).length = R_cells.card := by
  simp [cellTestList]

/-- Exact closed-form evaluation of `cellTests m (cellTestList L d M_sites R_cells A_pat)`! -/
theorem cellTests_eval_iff {Ω : Type*} (L d : ℕ) (M_sites : Finset (Site L))
    (m : Ω → Finset {x : Site L // x ∈ M_sites} → ℝ)
    (R_cells A_pat : Finset Point) (u : Ω) (S : Finset {x : Site L // x ∈ M_sites}) :
    cellTests m (cellTestList L d M_sites R_cells A_pat) u S =
      if ∀ c ∈ R_cells, (∃ x ∈ S, cellOf L d x.1 = c) ↔ c ∈ A_pat then m u S else 0 := by
  have hlist : ∀ (cs : List Point),
      cellTests m (cs.map fun c =>
        (univ.filter fun x : {x : Site L // x ∈ M_sites} => cellOf L d x.1 = c, decide (c ∈ A_pat))) u S =
      if ∀ c ∈ cs, (∃ x ∈ S, cellOf L d x.1 = c) ↔ c ∈ A_pat then m u S else 0 := by
    intro cs
    induction cs with
    | nil => simp [cellTests]
    | cons c cs ih =>
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      let C_set : Finset {x : Site L // x ∈ M_sites} := univ.filter fun x => cellOf L d x.1 = c
      change cellTests m ((C_set, decide (c ∈ A_pat)) ::
          cs.map fun c' => (univ.filter fun x : {x : Site L // x ∈ M_sites} => cellOf L d x.1 = c', decide (c' ∈ A_pat))) u S = _
      by_cases hc : c ∈ A_pat
      · have hdec : decide (c ∈ A_pat) = true := decide_eq_true hc
        rw [hdec]
        simp only [cellTests, onCell, scaleCoeff, ih]
        have hdisj : ¬ Disjoint C_set S ↔ ∃ x ∈ S, cellOf L d x.1 = c := by
          rw [Finset.not_disjoint_iff]
          constructor
          · rintro ⟨x, hx1, hx2⟩; exact ⟨x, hx2, (mem_filter.mp hx1).2⟩
          · rintro ⟨x, hxS, hxc⟩; exact ⟨x, mem_filter.mpr ⟨mem_univ x, hxc⟩, hxS⟩
        by_cases h1 : Disjoint C_set S
        · have hno : ¬ ∃ x ∈ S, cellOf L d x.1 = c := fun h => (hdisj.mpr h) h1
          rw [if_pos h1, mul_zero, if_neg (fun h => hno (h.1.mpr hc))]
        · have hyes : ∃ x ∈ S, cellOf L d x.1 = c := hdisj.mp h1
          rw [if_neg h1, mul_one]
          by_cases h2 : ∀ c' ∈ cs, (∃ x ∈ S, cellOf L d x.1 = c') ↔ c' ∈ A_pat
          · rw [if_pos h2, if_pos ⟨⟨fun _ => hc, fun _ => hyes⟩, h2⟩]
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
      · have hdec : decide (c ∈ A_pat) = false := decide_eq_false hc
        rw [hdec]
        simp only [cellTests, offCell, scaleCoeff, ih]
        have hdisj : Disjoint C_set S ↔ ¬ ∃ x ∈ S, cellOf L d x.1 = c := by
          rw [Finset.disjoint_left]
          constructor
          · rintro hd ⟨x, hxS, hxc⟩; exact hd (mem_filter.mpr ⟨mem_univ x, hxc⟩) hxS
          · intro hno x hx1 hxS; exact hno ⟨x, hxS, (mem_filter.mp hx1).2⟩
        by_cases h1 : Disjoint C_set S
        · have hno : ¬ ∃ x ∈ S, cellOf L d x.1 = c := hdisj.mp h1
          rw [if_pos h1, mul_one]
          by_cases h2 : ∀ c' ∈ cs, (∃ x ∈ S, cellOf L d x.1 = c') ↔ c' ∈ A_pat
          · rw [if_pos h2, if_pos ⟨⟨fun h => absurd h hno, fun h => absurd h hc⟩, h2⟩]
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
        · have hyes : ∃ x ∈ S, cellOf L d x.1 = c := Classical.byContradiction fun hno => h1 (hdisj.mpr hno)
          rw [if_neg h1, mul_zero, if_neg (fun h => hc (h.1.mp hyes))]
  simpa only [cellTestList, Finset.mem_toList] using hlist R_cells.toList

/-- Corner identity: if `cellTests m_base xs u = restrictTo F A_pat (m u)` for all `u`, then
`corner (cellTests m_base xs) i₀ j₀ (value m F A_pat s)` holds for all four corner sign weights! -/
theorem corner_value_of_cellTests {Ω I X : Type*} [DecidableEq I] [Fintype I] [DecidableEq X]
    {m m_base : Ω → Finset I → ℝ} {F : Finset I → Finset X} {A_pat : Finset X}
    {xs : List (Finset I × Bool)} {i₀ j₀ : I}
    (heq : ∀ u S, cellTests m_base xs u S = restrictTo F A_pat (m u) S) :
    corner (cellTests m_base xs) i₀ j₀ (value m F A_pat (fun _ => 1)) ∧
    corner (cellTests m_base xs) i₀ j₀ (value m F A_pat (walshSign j₀)) ∧
    corner (cellTests m_base xs) i₀ j₀ (value m F A_pat (walshSign i₀)) ∧
    corner (cellTests m_base xs) i₀ j₀ (value m F A_pat (fun S => walshSign i₀ S * walshSign j₀ S)) := by
  refine ⟨fun u => Or.inl ?_, fun u => Or.inr (Or.inr (Or.inl ?_)),
          fun u => Or.inr (Or.inl ?_), fun u => Or.inr (Or.inr (Or.inr ?_))⟩
  · unfold value series; exact sum_congr rfl fun S _ => by rw [heq u S, mul_one]
  · unfold value series switchBit scaleCoeff; exact sum_congr rfl fun S _ => by rw [heq u S]
  · unfold value series switchBit scaleCoeff; exact sum_congr rfl fun S _ => by rw [heq u S]
  · unfold value series switchBit scaleCoeff
    exact sum_congr rfl fun S _ => by rw [heq u S, mul_assoc]

/-- Integrability of `value m F A_pat s` for any bounded sign `s` and `Statistic` table `m`. -/
theorem integrable_value_of_stat {Ω I X : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
    [DecidableEq X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {m : Ω → Finset I → ℝ} (hm : ∀ S, Statistic (fun u => m u S))
    (F : Finset I → Finset X) (A_pat : Finset X) (s : Finset I → ℝ) :
    Integrable (value m F A_pat s) ν := by
  unfold value
  refine integrable_finset_sum _ fun S _ => ?_
  unfold restrictTo
  by_cases h : F S = A_pat
  · simp only [h, ↓reduceIte]
    exact (stat_int (hm S)).mul_const (s S)
  · simp only [h, ↓reduceIte, zero_mul]
    exact integrable_const 0

/-- Helper: characterizing `cellBlock d c = u` as `c ∈ blockCells (K_of_d d) u` for `c ∈ grid (N * K)`. -/
theorem cellBlock_eq_iff_mem_blockCells {N K : ℕ} (hK : 1 ≤ K) {u c : Point}
    (hc : c ∈ grid (N * K)) :
    (c.1 / K, c.2 / K) = u ↔ c ∈ blockCells K u := by
  simp only [blockCells, mem_product, mem_Ico, Prod.mk.injEq]
  have h1 := Nat.div_add_mod c.1 K; have hm1 := Nat.mod_lt c.1 hK
  have h2 := Nat.div_add_mod c.2 K; have hm2 := Nat.mod_lt c.2 hK
  have hc1 : K * (c.1 / K) = (c.1 / K) * K := mul_comm _ _
  have hc2 : K * (c.2 / K) = (c.2 / K) * K := mul_comm _ _
  have _ := hc
  constructor
  · rintro rfl
    dsimp only
    have hadd1 : (c.1 / K + 1) * K = (c.1 / K) * K + K := by ring
    have hadd2 : (c.2 / K + 1) * K = (c.2 / K) * K + K := by ring
    omega
  · rintro ⟨⟨hl1, hr1⟩, ⟨hl2, hr2⟩⟩
    have hadd1 : (u.1 + 1) * K = u.1 * K + K := by ring
    have hadd2 : (u.2 + 1) * K = u.2 * K + K := by ring
    apply Prod.ext
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := Nat.mul_le_mul_right K (show c.1 / K + 1 ≤ u.1 by omega)
        rw [Nat.add_mul, one_mul] at hm; omega
      · have hm := Nat.mul_le_mul_right K (show u.1 + 1 ≤ c.1 / K by omega)
        omega
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := Nat.mul_le_mul_right K (show c.2 / K + 1 ≤ u.2 by omega)
        rw [Nat.add_mul, one_mul] at hm; omega
      · have hm := Nat.mul_le_mul_right K (show u.2 + 1 ≤ c.2 / K by omega)
        omega

/-- Proof-irrelevant `ite` equality across distinct `Decidable` instances. -/
private lemma ite_dec_eq {α : Type*} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  by_cases h : p <;> simp [h]

/-- Proof-irrelevant `StrictLayerInput` transfer across distinct `DecidablePred` instances on `Finset.filter`. -/
private lemma strictLayerInput_of_sum_filter {I : Type} [Fintype I] [DecidableEq I]
    {r : ℕ} {loss : ℝ} {p : I → Prop} (d₁ d₂ : DecidablePred p) {f : I → ℝ} {x : ℝ}
    (hx : x = ∑ a ∈ @Finset.filter I p d₁ univ, f a)
    (h : StrictLayerInput r loss (∑ a ∈ @Finset.filter I p d₂ univ, f a)) :
    StrictLayerInput r loss x := by
  have hfilt : @Finset.filter I p d₁ univ = @Finset.filter I p d₂ univ := by
    ext a; simp [mem_filter]
  rw [hx, hfilt]; exact h

/-- Polymorphic `avgNorm` congruence avoiding `Decidable` instance clashes across modules. -/
private lemma avgNorm_congr {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {ν : Measure Ω} {m₁ m₂ : Ω → Finset I → ℝ} (h : ∀ u S, m₁ u S = m₂ u S) :
    avgNorm ν m₁ = avgNorm ν m₂ := by
  have heq : m₁ = m₂ := funext fun u => funext fun S => h u S
  rw [heq]

/-- Polymorphic wrapper constructing all four `StrictLayerEndpoint` records without unfolding
the disintegrated circuit integrand inside `whnf`. -/
private lemma endpoints_of_disint {Ω Ω' I I' X : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [DecidableEq X]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ν' : Measure Ω'} [IsProbabilityMeasure ν']
    {m m_in : Ω → Finset I → ℝ} {m_b : Ω' → Finset I' → ℝ}
    {F : Finset I → Finset X} {A_pat : Finset X} {xs : List (Finset I × Bool)}
    {i₀ j₀ : I} {C r : ℕ} {loss : ℝ}
    (hm_stat : ∀ S, Statistic (fun u => m u S))
    (hfl_in : FlipLaw ν m_in) (hfl_b : FlipLaw ν' m_b)
    (hlen : xs.length ≤ C)
    (hct : ∀ u S, cellTests m_in xs u S = restrictTo F A_pat (m u) S)
    (hdisint : avgNorm ν m_in = avgNorm ν' m_b)
    (hlayers : StrictLayerInput r loss (∑ S : Finset I', ∫ u, (m_b u S) ^ 2 ∂ν')) :
    StrictLayerEndpoint ν (value m F A_pat (fun _ => 1)) C r loss ∧
    StrictLayerEndpoint ν (value m F A_pat (walshSign j₀)) C r loss ∧
    StrictLayerEndpoint ν (value m F A_pat (walshSign i₀)) C r loss ∧
    StrictLayerEndpoint ν (value m F A_pat (fun S => walshSign i₀ S * walshSign j₀ S)) C r loss := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := corner_value_of_cellTests (i₀ := i₀) (j₀ := j₀) hct
  exact ⟨StrictLayerEndpoint.records hfl_in hfl_b xs hlen
           (integrable_value_of_stat hm_stat F A_pat _) hc1 hdisint hlayers,
         StrictLayerEndpoint.records hfl_in hfl_b xs hlen
           (integrable_value_of_stat hm_stat F A_pat _) hc2 hdisint hlayers,
         StrictLayerEndpoint.records hfl_in hfl_b xs hlen
           (integrable_value_of_stat hm_stat F A_pat _) hc3 hdisint hlayers,
         StrictLayerEndpoint.records hfl_in hfl_b xs hlen
           (integrable_value_of_stat hm_stat F A_pat _) hc4 hdisint hlayers⟩

/-- **Concrete `StrictLayerEndpoint` Constructor for a Separated Set `T_copy` Witnessing `A_pat`:**
Handles BOTH `T_copy.card = 0` (via `StrictLayerEndpoint.unconditioned`) AND `T_copy.card > 0`
(via `CircuitDisintegration.terminal_disintegration` + `concrete_layer_input` →
`StrictLayerEndpoint.records`) for ALL FOUR corner signs simultaneously! -/
theorem concrete_endpoints_for_copy {L d : ℕ}
    (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites})
    (hd16 : 16 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (hscale : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (W T_copy : Labels) (_hTW : T_copy ⊆ W) (hsepT : separated 5 T_copy)
    (U A_pat : Finset Point) (hA_sub_U : A_pat ⊆ U)
    (hU_card : U.card ≤ 9 * (K_of_d d) ^ 2 * W.card)
    (hU_sub_grid : U ⊆ grid (N_of_Ld L d * K_of_d d))
    (hrect_v : ∀ v ∈ T_copy, ∃ r0 r1 c0 c1 : ℕ,
      r0 ≤ r1 ∧ c0 ≤ c1 ∧
      r1 < N_of_Ld L d * K_of_d d ∧ c1 < N_of_Ld L d * K_of_d d ∧
      (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells (N_of_Ld L d) (K_of_d d) v ∧
      (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ U ∧
      (physRect L d r0 r1 c0 c1).card ≤ (120 * d * K_of_d d) ^ 2 ∧
      (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤ 18 * d ∧
      (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
        2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1))).card ∧
      2 * ((A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
          artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
        (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ∧
      (idleBound ((A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
          artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d : ℝ) * log 2 +
        forwardCostBound ((A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
          artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d +
        2 * lossOfD d ≤ swapPenalty (d / 8) (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card) :
    let ν := circuitFlipMeasure L d M_sites
    let m := circuitSignedWalsh L d M_sites
    let F : Finset {x : Site L // x ∈ M_sites} → Finset Point :=
      fun S => (S.image fun x => cellOf L d x.1) ∩ U
    let C := 9 * (K_of_d d) ^ 2 * W.card
    StrictLayerEndpoint ν (value m F A_pat (fun _ => 1)) C T_copy.card (lossOfD d) ∧
    StrictLayerEndpoint ν (value m F A_pat (walshSign j₀)) C T_copy.card (lossOfD d) ∧
    StrictLayerEndpoint ν (value m F A_pat (walshSign i₀)) C T_copy.card (lossOfD d) ∧
    StrictLayerEndpoint ν (value m F A_pat (fun S => walshSign i₀ S * walshSign j₀ S)) C T_copy.card (lossOfD d) := by
  intro ν m F C
  have hm_stat := circuitSignedWalsh_stat L d M_sites
  have hF_iff : ∀ S : Finset {x : Site L // x ∈ M_sites},
      F S = A_pat ↔ ∀ c ∈ U, (∃ x ∈ S, cellOf L d x.1 = c) ↔ c ∈ A_pat := fun S => by
    constructor
    · intro hEq c hcU
      rw [← hEq]; simp only [F, mem_inter, mem_image, hcU, and_true]
    · intro hall; ext c
      by_cases hcU : c ∈ U
      · simp only [F, mem_inter, mem_image, hcU, and_true]; exact hall c hcU
      · simp only [F, mem_inter, hcU, and_false, false_iff]; exact fun hcA => hcU (hA_sub_U hcA)
  -- Case 1: `T_copy.card = 0` → `StrictLayerEndpoint.unconditioned`!
  by_cases hr0 : T_copy.card = 0
  · let xs := cellTestList L d M_sites U A_pat
    have hlen : xs.length ≤ C := by
      rw [cellTestList_length]; exact hU_card
    have hct_eq : ∀ u S, cellTests m xs u S = restrictTo F A_pat (m u) S := fun u S => by
      rw [cellTests_eval_iff]; unfold restrictTo; simp only [hF_iff]
    obtain ⟨hc1, hc2, hc3, hc4⟩ := corner_value_of_cellTests (i₀ := i₀) (j₀ := j₀) hct_eq
    have hfl := circuitSignedWalsh_flipLaw L d M_sites
    have hnorm : avgNorm ν m ≤ 1 := le_of_eq (circuitSignedWalsh_avgNorm_eq_one L d M_sites)
    exact ⟨StrictLayerEndpoint.unconditioned hr0 hfl xs hlen (integrable_value_of_stat hm_stat F A_pat _) hc1 hnorm,
           StrictLayerEndpoint.unconditioned hr0 hfl xs hlen (integrable_value_of_stat hm_stat F A_pat _) hc2 hnorm,
           StrictLayerEndpoint.unconditioned hr0 hfl xs hlen (integrable_value_of_stat hm_stat F A_pat _) hc3 hnorm,
           StrictLayerEndpoint.unconditioned hr0 hfl xs hlen (integrable_value_of_stat hm_stat F A_pat _) hc4 hnorm⟩
  · -- Case 2: `r := T_copy.card > 0` → `terminal_disintegration` + `concrete_layer_input` → `StrictLayerEndpoint.records`!
    let r := T_copy.card
    let eT : Fin r ≃ ↥T_copy := (Fintype.equivFinOfCardEq (Fintype.card_coe T_copy)).symm
    have hchoose : ∀ i : Fin r, ∃ r0 r1 c0 c1 : ℕ,
        r0 ≤ r1 ∧ c0 ≤ c1 ∧
        r1 < N_of_Ld L d * K_of_d d ∧ c1 < N_of_Ld L d * K_of_d d ∧
        (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells (N_of_Ld L d) (K_of_d d) (eT i).1 ∧
        (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ U ∧
        (physRect L d r0 r1 c0 c1).card ≤ (120 * d * K_of_d d) ^ 2 ∧
        (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤ 18 * d ∧
        (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
          2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1))).card ∧
        2 * ((A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
            artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
          (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ∧
        (idleBound ((A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
            artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d : ℝ) * log 2 +
          forwardCostBound ((A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
            artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d +
          2 * lossOfD d ≤ swapPenalty (d / 8) (A_pat ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card :=
      fun i => hrect_v (eT i).1 (eT i).2
    choose r0 r1 c0 c1 hspec using hchoose
    let V_cells : Fin r → Finset Point := fun i => Icc (r0 i) (r1 i) ×ˢ Icc (c0 i) (c1 i)
    let A_cells : Fin r → Finset Point := fun i => A_pat ∩ V_cells i
    let V_rect : Fin r → Finset (Site L) := fun i => physRect L d (r0 i) (r1 i) (c0 i) (c1 i)
    let A_star : Fin r → Finset (Site L) := fun i => (A_cells i).biUnion (cellSites L d)
    have hA_sub_V : ∀ i, A_star i ⊆ V_rect i := fun i => by
      dsimp only [A_star, V_rect]; rw [physRect_eq_biUnion_cells (by omega) hN]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ inter_subset_right
    -- Pairwise `gridDist > 2 d` between `V_rect i` and `V_rect j` (`i ≠ j`) via `separated_5_blocks_dist_gt_2d`!
    have hsep_phys : ∀ i j : Fin r, i ≠ j → ∀ x ∈ V_rect i, ∀ y ∈ V_rect j, 2 * d < gridDist x y := by
      intro i j hij x hx y hy
      have hne_v : (eT i).1 ≠ (eT j).1 := fun h => hij (eT.injective (Subtype.ext h))
      have hsep5 : (eT i).1.1 + 5 ≤ (eT j).1.1 ∨ (eT j).1.1 + 5 ≤ (eT i).1.1 ∨
          (eT i).1.2 + 5 ≤ (eT j).1.2 ∨ (eT j).1.2 + 5 ≤ (eT i).1.2 :=
        hsepT (eT i).1 (eT i).2 (eT j).1 (eT j).2 hne_v
      have htouch_of : ∀ (k : Fin r) (z : Site L), z ∈ V_rect k → touch (blockOf L d z) (eT k).1 := by
        intro k z hz
        dsimp only [V_rect] at hz; rw [physRect_eq_biUnion_cells (by omega) hN] at hz
        rcases mem_biUnion.mp hz with ⟨c, hcV, hzc⟩
        have hc_nhbd := (hspec k).2.2.2.2.1 hcV
        rcases mem_biUnion.mp hc_nhbd with ⟨w, hw, hcw⟩
        have hcz : cellOf L d z = c := (mem_filter.mp hzc).2
        have hbw : blockOf L d z = w := by
          unfold blockOf; rw [hcz]
          exact (cellBlock_eq_iff_mem_blockCells (K_of_d_pos (by omega))
            (hU_sub_grid ((hspec k).2.2.2.2.2.1 hcV))).mpr hcw
        rw [hbw]
        have ht := (mem_filter.mp hw).2
        unfold touch at ht ⊢; omega
      exact separated_5_blocks_dist_gt_2d (by omega) hN hsep5 (htouch_of i x hx) (htouch_of j y hy)
    -- Split `U = U_in ⊔ U_out`, where `U_in = ⋃_i V_cells i`!
    let U_in : Finset Point := univ.biUnion V_cells
    let U_out : Finset Point := U \ U_in
    let V_union : Finset (Site L) := univ.biUnion V_rect
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let keep_in : Finset {x : Site L // x ∈ A_kept} → Prop := fun S =>
      ∀ i : Fin r, ∀ u ∈ A_cells i, ∃ a ∈ S, cellOf L d a.1 = u
    let m_in : ((Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff m fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep_in (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    -- Prove `cellTests m_in (cellTestList L d M_sites U_out A_pat) u S = restrictTo F A_pat (m u) S`!
    have hm_in_iff : ∀ S : Finset {x : Site L // x ∈ M_sites},
        ((S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
          keep_in (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
            ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S)) ↔
        (∀ c ∈ U_in, (∃ x ∈ S, cellOf L d x.1 = c) ↔ c ∈ A_pat) := by
      intro S
      constructor
      · rintro ⟨hsub, hkeep⟩ c hc_in
        rcases mem_biUnion.mp hc_in with ⟨i, _, hci⟩
        constructor
        · rintro ⟨x, hxS, rfl⟩
          have hx_in_V : x.1 ∈ V_rect i := by
            dsimp only [V_rect]; rw [physRect_eq_biUnion_cells (by omega) hN]
            exact mem_biUnion.mpr ⟨cellOf L d x.1, hci, mem_filter.mpr ⟨mem_univ x.1, rfl⟩⟩
          have hx_not_E : x.1 ∉ E_sites := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ i, hx_in_V⟩)
          have hx_A : x.1 ∈ A_kept :=
            (mem_union.mp (hsub (mem_image_of_mem _ hxS))).resolve_left hx_not_E
          rcases mem_biUnion.mp (mem_inter.mp hx_A).1 with ⟨j, _, hxj⟩
          rcases mem_biUnion.mp hxj with ⟨c', hc'A, hxc'⟩
          rw [(mem_filter.mp hxc').2]
          exact (mem_inter.mp hc'A).1
        · intro hcA
          obtain ⟨a, ha_f, ha_c⟩ := hkeep i c (mem_inter.mpr ⟨hcA, hci⟩)
          exact ⟨⟨a.1, (mem_inter.mp a.2).2⟩, (mem_filter.mp ha_f).2, ha_c⟩
      · intro hall
        refine ⟨fun x hx => ?_, fun i c hc => ?_⟩
        · rcases mem_image.mp hx with ⟨a, haS, rfl⟩
          by_cases hv : a.1 ∈ V_union
          · refine mem_union_right _ (mem_inter.mpr ⟨?_, a.2⟩)
            rcases mem_biUnion.mp hv with ⟨i, _, hai⟩
            dsimp only [V_rect] at hai; rw [physRect_eq_biUnion_cells (by omega) hN] at hai
            rcases mem_biUnion.mp hai with ⟨c, hcV, hac⟩
            have hcell : cellOf L d a.1 = c := (mem_filter.mp hac).2
            have hcA : c ∈ A_pat := (hall c (mem_biUnion.mpr ⟨i, mem_univ i, hcV⟩)).mp ⟨a, haS, hcell⟩
            exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨c, mem_inter.mpr ⟨hcA, hcV⟩, hac⟩⟩
          · exact mem_union_left _ (mem_sdiff.mpr ⟨a.2, hv⟩)
        · have ⟨hcA, hcV⟩ := mem_inter.mp hc
          obtain ⟨a, haS, hac⟩ := (hall c (mem_biUnion.mpr ⟨i, mem_univ i, hcV⟩)).mpr hcA
          have ha_ak : a.1 ∈ A_kept := mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i,
            mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨mem_univ a.1, hac⟩⟩⟩, a.2⟩
          exact ⟨⟨a.1, ha_ak⟩, mem_filter.mpr ⟨mem_univ _, haS⟩, hac⟩
    let xs_out := cellTestList L d M_sites U_out A_pat
    have hxs_len : xs_out.length ≤ C := by
      rw [cellTestList_length]
      exact (card_le_card sdiff_subset).trans hU_card
    have hct_eq : ∀ u S, cellTests m_in xs_out u S = restrictTo F A_pat (m u) S := fun u S => by
      rw [cellTests_eval_iff]
      unfold m_in scaleCoeff restrictTo
      dsimp only
      by_cases h1 : ∀ c ∈ U_out, (∃ x ∈ S, cellOf L d x.1 = c) ↔ c ∈ A_pat
      · rw [if_pos h1]
        by_cases h2 : ∀ c ∈ U_in, (∃ x ∈ S, cellOf L d x.1 = c) ↔ c ∈ A_pat
        · have hm_cond : S.image Subtype.val ⊆ E_sites ∪ A_kept ∧
              keep_in (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
                ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) := (hm_in_iff S).mpr h2
          have hF_eq : F S = A_pat := (hF_iff S).mpr fun c hcU => by
            by_cases hci : c ∈ U_in
            · exact h2 c hci
            · exact h1 c (mem_sdiff.mpr ⟨hcU, hci⟩)
          rw [if_pos hm_cond, if_pos hF_eq, mul_one]
        · have hm_ncond : ¬ (S.image Subtype.val ⊆ E_sites ∪ A_kept ∧
              keep_in (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
                ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S)) := fun h => h2 ((hm_in_iff S).mp h)
          have hF_ne : F S ≠ A_pat := fun h => h2 fun c hci =>
            (hF_iff S).mp h c (by rcases mem_biUnion.mp hci with ⟨i, _, hi⟩; exact (hspec i).2.2.2.2.2.1 hi)
          rw [if_neg hm_ncond, if_neg hF_ne, mul_zero]
      · have hF_ne : F S ≠ A_pat := fun h => h1 fun c hco => (hF_iff S).mp h c (mem_sdiff.mp hco).1
        rw [if_neg h1, if_neg hF_ne]
    have hfl_in : FlipLaw ν m_in := flip_scaled (circuitSignedWalsh_flipLaw L d M_sites) _
    -- Invoke `CircuitDisintegration.terminal_disintegration` + `concrete_layer_input`!
    obtain ⟨Ξ, _, μ₀, _, ψ_cond, hψ_norm, hψ_meas, hfl_b, hdisint_raw, hsq_sum⟩ :=
      terminal_disintegration M_sites V_rect A_star hA_sub_V hsep_phys keep_in
    have hdisint := (avgNorm_congr (m₁ := m_in) fun u S => by
      unfold m_in scaleCoeff; dsimp only
      exact congrArg (m u S * ·) (ite_dec_eq _ _ 1 0)).trans hdisint_raw
    have hcli := concrete_layer_input M_sites r0 r1 c0 c1 A_cells hd16 hN halpha_pos halpha_le hscale
      (fun i => ⟨(hspec i).1, (hspec i).2.1, (hspec i).2.2.1, (hspec i).2.2.2.1, inter_subset_right,
        (hspec i).2.2.2.2.2.2.1, (hspec i).2.2.2.2.2.2.2.1, (hspec i).2.2.2.2.2.2.2.2.1,
        (hspec i).2.2.2.2.2.2.2.2.2.1, (hspec i).2.2.2.2.2.2.2.2.2.2⟩)
      hsep_phys μ₀ ψ_cond hψ_norm hψ_meas
    have hlayers := strictLayerInput_of_sum_filter _ _ hsq_sum hcli
    exact endpoints_of_disint hm_stat hfl_in hfl_b hxs_len hct_eq hdisint hlayers

/-- Helper: physical rectangle cardinality bound `(physRect L d r0 r1 c0 c1).card ≤ (120 * d * K)^2`
whenever `r1 - r0 + 1 ≤ 3 * K` and `c1 - c0 + 1 ≤ 3 * K`! -/
theorem physRect_card_le_120 {L d r0 r1 c0 c1 : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (hr3 : r1 - r0 + 1 ≤ 3 * K_of_d d) (hc3 : c1 - c0 + 1 ≤ 3 * K_of_d d) :
    (physRect L d r0 r1 c0 c1).card ≤ (120 * d * K_of_d d) ^ 2 := by
  set K := K_of_d d
  set M := N_of_Ld L d * K
  set x0 := axisStart L M r0; set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0; set y1 := axisStart L M (c1 + 1) - 1
  have hK : 1 ≤ K := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  rw [physRect_eq_boxSites hd hN]
  have hx1L : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hy1L : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hcard_eq : (boxSites L x0 x1 y0 y1).card = (x1 + 1 - x0) * (y1 + 1 - y0) := by
    have hbij : (boxSites L x0 x1 y0 y1).card = (Icc x0 x1 ×ˢ Icc y0 y1).card := by
      refine Finset.card_bij (fun x _ => siteToPoint x) ?_ ?_ ?_
      · intro x hx; have hx' := (mem_filter.mp hx).2
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hx'.1, hx'.2.1⟩, mem_Icc.mpr ⟨hx'.2.2.1, hx'.2.2.2⟩⟩
      · intro x₁ _ x₂ _ h; exact siteToPoint_injective L h
      · intro p hp; have ⟨hp1, hp2⟩ := mem_product.mp hp
        have hp1' := mem_Icc.mp hp1; have hp2' := mem_Icc.mp hp2
        exact ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩),
          mem_filter.mpr ⟨mem_univ _, hp1'.1, hp1'.2, hp2'.1, hp2'.2⟩, rfl⟩
    rw [hbij, card_product, Nat.card_Icc, Nat.card_Icc]
  rw [hcard_eq, sq]
  have h3mul : 3 * K * (40 * d) = 120 * d * K := by ring
  have hx_le : x1 + 1 - x0 ≤ 120 * d * K := by
    have hgap := axisStart_gap_le (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    have hmul := Nat.mul_le_mul (show r1 + 1 - r0 ≤ 3 * K by omega) hwb.2
    dsimp only [x0, x1] at *; omega
  have hy_le : y1 + 1 - y0 ≤ 120 * d * K := by
    have hgap := axisStart_gap_le (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    have hmul := Nat.mul_le_mul (show c1 + 1 - c0 ≤ 3 * K by omega) hwb.2
    dsimp only [y0, y1] at *; omega
  exact Nat.mul_le_mul hx_le hy_le

/-- **Concrete `StrictLayerBoxes` on the Actual Depth-`d` 2D Random Circuit (SM Secs. II–III):** -/
def concrete_layer_boxes {d : ℕ}
    (hd16 : 16 ≤ d)
    (hscale_box : 50 * (3 * ((9 * (K_of_d d) ^ 2 : ℕ) : ℝ) + 49) ≤ lossOfD d)
    (h9K2 : 9 * (K_of_d d) ^ 2 ≤ 18 * d)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (halpha_t : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (hfeas : ∀ k b : ℕ,
      (((K_of_d d) ^ 2 ≤ 200 * k ∧ b ≤ 6 * K_of_d d) ∨
       (1 ≤ k ∧ (b : ℝ) / (k : ℝ) ≤ log (9 * (K_of_d d : ℝ) ^ 2) / ((K_of_d d / 4 - 1 : ℕ) : ℝ))) →
      2 * b ≤ k ∧
      (idleBound b d : ℝ) * log 2 + forwardCostBound b d + 2 * lossOfD d ≤ swapPenalty (d / 8) k)
    (hK8 : 8 ≤ K_of_d d)
    {L : ℕ} (hN : 1 ≤ N_of_Ld L d)
    (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) :
    StrictLayerBoxes (circuitFlipMeasure L d M_sites) (circuitSignedWalsh L d M_sites)
      i₀ j₀ (N_of_Ld L d) (fun S => defectBlocks L d (S.image Subtype.val)) Point := by
  set N := N_of_Ld L d
  set K := K_of_d d
  set M := N * K
  refine {
    limit := 9 * K ^ 2
    loss := lossOfD d
    scale := hscale_box
    inside := fun S => defectBlocks_sub_grid L d (S.image Subtype.val)
    localize := fun W hW => ?_
  }
  let U : Finset Point := W.biUnion (nhbdCells N K)
  let F : Finset {x : Site L // x ∈ M_sites} → Finset Point :=
    fun S => (S.image fun x => cellOf L d x.1) ∩ U
  let J : Finset Point → Prop := fun P =>
    ∀ v ∈ W,
      ((∃ u ∈ grid N, touch v u ∧ isDenseCount K (P ∩ blockCells K u).card) ∧
       (∃ u ∈ grid N, touch v u ∧ ¬ isDenseCount K (P ∩ blockCells K u).card)) ∨
      (¬ isDenseCount K (P ∩ blockCells K v).card ∧ 0 < (P ∩ blockCells K v).card)
  have hU_card : U.card ≤ 9 * K ^ 2 * W.card := by
    calc U.card ≤ ∑ v ∈ W, (nhbdCells N K v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ W, (9 * K ^ 2) := sum_le_sum fun v _ => nhbdCells_card_le N K v
      _ = 9 * K ^ 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hU_sub_grid : U ⊆ grid M := fun c hc => by
    rcases mem_biUnion.mp hc with ⟨v, _, hcv⟩
    rcases mem_biUnion.mp hcv with ⟨u, hu, hcu⟩
    have hu' := grid_mem.mp (mem_filter.mp hu).1
    have hcu' := mem_product.mp hcu
    have h1 := mem_Ico.mp hcu'.1; have h2 := mem_Ico.mp hcu'.2
    have hm1 : (u.1 + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
    have hm2 : (u.2 + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
    exact grid_mem.mpr ⟨by omega, by omega⟩
  have hF_union : ∀ A C : Finset {x : Site L // x ∈ M_sites}, F (A ∪ C) = F A ∪ F C := fun A C => by
    dsimp only [F]; rw [Finset.image_union, Finset.union_inter_distrib_right]
  have hocc_eq : ∀ (S : Finset {x : Site L // x ∈ M_sites}) (v : Point), v ∈ W →
      ∀ u ∈ grid N, touch v u →
      blockOccCount L d (S.image Subtype.val) u = (F S ∩ blockCells K u).card := by
    intro S v hv u hu htu
    have hblk_sub_U : blockCells K u ⊆ U :=
      (subset_biUnion_of_mem (blockCells K) (mem_filter.mpr ⟨hu, htu⟩)).trans
        (subset_biUnion_of_mem (nhbdCells N K) hv)
    unfold blockOccCount occCells
    congr 1; ext c
    simp only [F, mem_filter, mem_inter, mem_image]
    constructor
    · rintro ⟨⟨x, ⟨a, haS, rfl⟩, rfl⟩, hcb⟩
      have hc_grid : cellOf L d a.1 ∈ grid M := cellOf_in_grid (by omega) hN a.1
      have hcb_mem : cellOf L d a.1 ∈ blockCells K u :=
        (cellBlock_eq_iff_mem_blockCells (K_of_d_pos (by omega)) hc_grid).mp hcb
      exact ⟨⟨⟨a, haS, rfl⟩, hblk_sub_U hcb_mem⟩, hcb_mem⟩
    · rintro ⟨⟨⟨a, haS, rfl⟩, _⟩, hcb_mem⟩
      have hc_grid : cellOf L d a.1 ∈ grid M := cellOf_in_grid (by omega) hN a.1
      exact ⟨⟨a.1, ⟨a, haS, rfl⟩, rfl⟩,
        (cellBlock_eq_iff_mem_blockCells (K_of_d_pos (by omega)) hc_grid).mpr hcb_mem⟩
  refine ⟨F, U, J, hU_card, fun _ => inter_subset_right, fun A C => ?_, fun A₁ hA₁ A₂ hA₂ hJ => ?_⟩
  · -- `W ⊆ defectBlocks L d ((A ∪ C).image Subtype.val) ↔ J (F A ∪ F C)`!
    rw [← hF_union A C]
    constructor
    · intro hsub v hv
      have hv_def := (mem_filter.mp (hsub hv)).2
      rcases hv_def with ⟨⟨u₁, hu₁, ht₁, hd₁⟩, ⟨u₂, hu₂, ht₂, hs₂⟩⟩ | ⟨hs, hpos⟩
      · left; exact ⟨⟨u₁, hu₁, ht₁, hocc_eq (A ∪ C) v hv u₁ hu₁ ht₁ ▸ hd₁⟩,
                     ⟨u₂, hu₂, ht₂, hocc_eq (A ∪ C) v hv u₂ hu₂ ht₂ ▸ hs₂⟩⟩
      · right; have htv : touch v v := by unfold touch; omega
        exact ⟨hocc_eq (A ∪ C) v hv v (hW hv) htv ▸ hs, hocc_eq (A ∪ C) v hv v (hW hv) htv ▸ hpos⟩
    · intro hJ' v hv
      refine mem_filter.mpr ⟨hW hv, ?_⟩
      rcases hJ' v hv with ⟨⟨u₁, hu₁, ht₁, hd₁⟩, ⟨u₂, hu₂, ht₂, hs₂⟩⟩ | ⟨hs, hpos⟩
      · left; exact ⟨⟨u₁, hu₁, ht₁, (hocc_eq (A ∪ C) v hv u₁ hu₁ ht₁).symm ▸ hd₁⟩,
                     ⟨u₂, hu₂, ht₂, (hocc_eq (A ∪ C) v hv u₂ hu₂ ht₂).symm ▸ hs₂⟩⟩
      · right; have htv : touch v v := by unfold touch; omega
        exact ⟨(hocc_eq (A ∪ C) v hv v (hW hv) htv).symm ▸ hs, (hocc_eq (A ∪ C) v hv v (hW hv) htv).symm ▸ hpos⟩
  · -- `StrictLayerPattern`: select a mixed or sparse rectangle for every `v ∈ W`, splitting by `copy`!
    have hsel : ∀ v ∈ W, ∃ (r0 r1 c0 c1 : ℕ) (copy : Bool),
        r0 ≤ r1 ∧ c0 ≤ c1 ∧ r1 < M ∧ c1 < M ∧
        (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells N K v ∧
        (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ U ∧
        (physRect L d r0 r1 c0 c1).card ≤ (120 * d * K) ^ 2 ∧
        let A_c := if copy then A₂ else A₁
        let V := Icc r0 r1 ×ˢ Icc c0 c1
        (A_c ∩ V).card ≤ 18 * d ∧
        (A_c ∩ V).card ≤ 2 * (V \ (A_c ∩ V)).card ∧
        2 * ((A_c ∩ V) ∩ artificialCells M V).card ≤ (A_c ∩ V).card ∧
        (idleBound ((A_c ∩ V) ∩ artificialCells M V).card d : ℝ) * log 2 +
          forwardCostBound ((A_c ∩ V) ∩ artificialCells M V).card d +
          2 * lossOfD d ≤ swapPenalty (d / 8) (A_c ∩ V).card := by
      intro v hv
      by_cases hmixed : (∃ u ∈ grid N, touch v u ∧ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u).card) ∧
          (∃ u ∈ grid N, touch v u ∧ ¬ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u).card)
      · obtain ⟨r0, r1, c0, c1, copy, hr01, hc01, hrM, hcM, hr3, hc3, hV_nhbd, hk_lo, hk_hi, hempty, hb_le⟩ :=
          select_mixed_rect (K_of_d_pos (by omega)) (hW hv) A₁ A₂ hmixed.1 hmixed.2
        have ⟨h2b, hdep⟩ := hfeas _ _ (Or.inl ⟨hk_lo, hb_le⟩)
        have hA_art_eq : ((if copy then A₂ else A₁) ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
            artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1) =
            (if copy then A₂ else A₁) ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1) := by
          ext p; simp only [mem_inter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, (mem_filter.mp h3).1⟩, h3⟩⟩
        have hk18 : ((if copy then A₂ else A₁) ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤ 18 * d := by
          have h9 : 9 * K ^ 2 ≤ 18 * d := h9K2
          have hhi : 100 * ((if copy then A₂ else A₁) ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤ 101 * K ^ 2 := hk_hi
          omega
        refine ⟨r0, r1, c0, c1, copy, hr01, hc01, hrM, hcM, hV_nhbd,
          hV_nhbd.trans (subset_biUnion_of_mem (nhbdCells N K) hv),
          physRect_card_le_120 (by omega) hN hr01 hc01 hrM hcM hr3 hc3,
          hk18, hempty, hA_art_eq ▸ h2b, hA_art_eq ▸ hdep⟩
      · -- Not mixed: by `hJ v hv`, `v` is sparse & occupied, AND every block touching `v` is sparse!
        have hsp_v : ¬ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K v).card ∧
            0 < ((A₁ ∪ A₂) ∩ blockCells K v).card := by
          rcases hJ v hv with h | h
          · exact absurd h hmixed
          · exact h
        have hall_sparse : ∀ u ∈ grid N, touch v u → ¬ isDenseCount K ((A₁ ∪ A₂) ∩ blockCells K u).card := by
          intro u hu htu hdu
          exact hmixed ⟨⟨u, hu, htu, hdu⟩, ⟨v, hW hv, by unfold touch; omega, hsp_v.1⟩⟩
        obtain ⟨r0, r1, c0, c1, copy, hr01, hc01, hrM, hcM, hr3, hc3, hV_nhbd, hk_pos, hk_hi, hempty, hrat⟩ :=
          select_sparse_rect hK8 hN (hW hv) A₁ A₂ hall_sparse (Finset.card_pos.mp hsp_v.2)
        have ⟨h2b, hdep⟩ := hfeas _ _ (Or.inr ⟨hk_pos, hrat⟩)
        have hA_art_eq : ((if copy then A₂ else A₁) ∩ (Icc r0 r1 ×ˢ Icc c0 c1)) ∩
            artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1) =
            (if copy then A₂ else A₁) ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1) := by
          ext p; simp only [mem_inter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, (mem_filter.mp h3).1⟩, h3⟩⟩
        have hk18 : ((if copy then A₂ else A₁) ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤ 18 * d := by
          have h9 : 9 * K ^ 2 ≤ 18 * d := h9K2
          have hhi : 100 * ((if copy then A₂ else A₁) ∩ (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤ 9 * K ^ 2 := hk_hi
          omega
        refine ⟨r0, r1, c0, c1, copy, hr01, hc01, hrM, hcM, hV_nhbd,
          hV_nhbd.trans (subset_biUnion_of_mem (nhbdCells N K) hv),
          physRect_card_le_120 (by omega) hN hr01 hc01 hrM hcM hr3 hc3,
          hk18, hempty, hA_art_eq ▸ h2b, hA_art_eq ▸ hdep⟩
    let copyOf (v : Point) : Bool :=
      if hv : v ∈ W then (hsel v hv).choose_spec.choose_spec.choose_spec.choose_spec.choose else false
    refine ⟨W.filter fun v => copyOf v = false, fun T hTW hsepT => ?_⟩
    have hsep_inter : separated 5 (T ∩ W.filter fun v => copyOf v = false) := fun x hx y hy hne =>
      hsepT x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hne
    have hsep_sdiff : separated 5 (T \ W.filter fun v => copyOf v = false) := fun x hx y hy hne =>
      hsepT x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hne
    have hE1 := concrete_endpoints_for_copy M_sites i₀ j₀ hd16 hN halpha_pos halpha_le halpha_t
      W (T ∩ W.filter fun v => copyOf v = false) (inter_subset_left.trans hTW) hsep_inter
      U A₁ hA₁ hU_card hU_sub_grid fun v hv => by
        have hvW : v ∈ W := hTW (mem_inter.mp hv).1
        have hcf : copyOf v = false := (mem_filter.mp (mem_inter.mp hv).2).2
        have hsp := (hsel v hvW).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        have hc_eq : (hsel v hvW).choose_spec.choose_spec.choose_spec.choose_spec.choose = false := by
          simpa only [copyOf, hvW, ↓reduceDIte] using hcf
        simp only [hc_eq, Bool.false_eq_true, ↓reduceIte] at hsp
        exact ⟨_, _, _, _, hsp⟩
    have hE2 := concrete_endpoints_for_copy M_sites i₀ j₀ hd16 hN halpha_pos halpha_le halpha_t
      W (T \ W.filter fun v => copyOf v = false) (sdiff_subset.trans hTW) hsep_sdiff
      U A₂ hA₂ hU_card hU_sub_grid fun v hv => by
        have hvW : v ∈ W := hTW (mem_sdiff.mp hv).1
        have hct : copyOf v = true := by
          have hnot := (mem_sdiff.mp hv).2
          have hne : copyOf v ≠ false := fun hf => hnot (mem_filter.mpr ⟨hvW, hf⟩)
          cases hc : copyOf v <;> simp_all
        have hsp := (hsel v hvW).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        have hc_eq : (hsel v hvW).choose_spec.choose_spec.choose_spec.choose_spec.choose = true := by
          simpa only [copyOf, hvW, ↓reduceDIte] using hct
        simp only [hc_eq, ↓reduceIte] at hsp
        exact ⟨_, _, _, _, hsp⟩
    exact ⟨hE1.1, hE1.2.1, hE2.2.2.1, hE2.2.2.2⟩

/-! ## 5. Concrete Proposition 1 (`concrete_two_point_estimate` & `concrete_pair_records`, SM Eq. S4) -/

/-- `LocalMoments` transfers from `circuitBorn L d U` to `marginalDist L d M_sites U`. -/
private lemma marginalDist_localMoments {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M_sites : Finset (Site L)) (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    LocalMoments (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1)
      (walsh (marginalDist L d M_sites U)) := by
  have hfull := circuit_block_localMoments hd hN U
  intro A B hdisj
  rw [walsh_marginalDist, walsh_marginalDist, walsh_marginalDist, Finset.image_union]
  refine hfull (A.image Subtype.val) (B.image Subtype.val) ?_
  intro x hx y hy
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases mem_image.mp hy with ⟨b, hb, rfl⟩
  exact hdisj a ha b hb

/-- Fixed-depth concrete Proposition 1 (`StrictPairRecords` + explicit bound). -/
private lemma concrete_two_point_at_d {d : ℕ}
    (hd16 : 16 ≤ d)
    (hscale_box : 50 * (3 * ((9 * (K_of_d d) ^ 2 : ℕ) : ℝ) + 49) ≤ lossOfD d)
    (h9K2 : 9 * (K_of_d d) ^ 2 ≤ 18 * d)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (halpha_t : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (hfeas : ∀ k b : ℕ,
      (((K_of_d d) ^ 2 ≤ 200 * k ∧ b ≤ 6 * K_of_d d) ∨
       (1 ≤ k ∧ (b : ℝ) / (k : ℝ) ≤ log (9 * (K_of_d d : ℝ) ^ 2) / ((K_of_d d / 4 - 1 : ℕ) : ℝ))) →
      2 * b ≤ k ∧
      (idleBound b d : ℝ) * log 2 + forwardCostBound b d + 2 * lossOfD d ≤ swapPenalty (d / 8) k)
    (hK8 : 8 ≤ K_of_d d)
    {L R : ℕ} (hN : 1 ≤ N_of_Ld L d)
    (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) (P : Labels)
    (hP : P ⊆ grid (N_of_Ld L d))
    (hPun : ∀ x : {x : Site L // x ∈ M_sites}, blockOf L d x.1 ∉ P)
    (hProw : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1)
    (hspan : spanAtLeast (blockOf L d i₀.1) (blockOf L d j₀.1) R) :
    StrictPairRecords (N_of_Ld L d) R P.card
      (pairMean (circuitFlipMeasure L d M_sites)
        (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀) ∧
    pairMean (circuitFlipMeasure L d M_sites)
      (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ ≤
      16 * exp 1 * (((N_of_Ld L d : ℝ) ^ 2) * exp (-(1 : ℝ) * R) + exp (-(1 : ℝ) * P.card)) := by
  have hProw' : Set.InjOn Prod.fst (↑P : Set Point) := fun a ha b hb h =>
    Classical.byContradiction fun hne => hProw a ha b hb hne h
  have hL : BlockLayout (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1)
      (N_of_Ld L d) R P (fun S => defectBlocks L d (S.image Subtype.val)) i₀ j₀ := {
    inside := fun x => blockOf_in_grid (by omega) hN x.1
    holes := hP
    unread := hPun
    distinct := hProw'
    distance := hspan
    marked := fun S => by
      have himg : S.image (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1) =
          (S.image Subtype.val).image (blockOf L d) := by ext v; simp
      rw [himg]
      exact defectBlocks_markedBoundary (by omega) hN (S.image Subtype.val)
  }
  have hboxes := concrete_layer_boxes hd16 hscale_box h9K2 halpha_pos halpha_le halpha_t hfeas hK8 hN M_sites i₀ j₀
  have ⟨hmi, hmn⟩ := circuitFlip_cellEntries_mass_eq_one L d M_sites i₀ j₀
  set Ω := (Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)
  set p : Ω → ({x : Site L // x ∈ M_sites} → Bool) → ℝ := fun u => marginalDist L d M_sites u.1
  set z : Ω → ({x : Site L // x ∈ M_sites} → Bool) := Prod.snd
  have hp : ∀ u y, 0 ≤ p u y := fun u y => marginalDist_nonneg L d M_sites u.1 y
  have hlocal : ∀ u, LocalMoments (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1) (walsh (p u)) :=
    fun u => marginalDist_localMoments (by omega) hN M_sites u.1
  have hstat : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S) := circuitSignedWalsh_stat L d M_sites
  have hrec : StrictPairRecords (N_of_Ld L d) R P.card
      (pairMean (circuitFlipMeasure L d M_sites) p z i₀ j₀) :=
    StrictPairRecords.region hL p z hp hmi hmn hlocal hstat hboxes rfl
  exact ⟨hrec, strict_bound_pair hrec⟩

/-- **Concrete Proposition 1 (SM Eq. S4) on the Actual Depth-`d` 2D Random Circuit:**
There exists an explicit depth threshold `d₀ ≥ 16` such that for ALL depths `d ≥ d₀`, ALL grid
sizes `L` with `N_of_Ld L d ≥ 1`, ALL measured site subsets `M_sites ⊆ Site L`, ALL distinct
measured sites `i₀, j₀ ∈ M_sites` separated by `R` coarse blocks (`spanAtLeast`), and ALL sets
`P ⊆ grid N` of unread coarse blocks in distinct rows (disjoint from `blockOf '' M_sites`):
`pairMean (circuitFlipMeasure L d M_sites) (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀`
`≤ 16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-R) + exp (-P.card))`! -/
theorem concrete_two_point_estimate :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L R : ℕ), 1 ≤ N_of_Ld L d →
      ∀ (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) (P : Labels),
        P ⊆ grid (N_of_Ld L d) →
        (∀ x : {x : Site L // x ∈ M_sites}, blockOf L d x.1 ∉ P) →
        (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) →
        spanAtLeast (blockOf L d i₀.1) (blockOf L d j₀.1) R →
        StrictPairRecords (N_of_Ld L d) R P.card
          (pairMean (circuitFlipMeasure L d M_sites)
            (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀) ∧
        pairMean (circuitFlipMeasure L d M_sites)
          (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ ≤
          16 * exp 1 * (((N_of_Ld L d : ℝ) ^ 2) * exp (-(1 : ℝ) * R) + exp (-(1 : ℝ) * P.card)) := by
  obtain ⟨d₀, hd₀16, hfeas_all⟩ := exists_d0_feasibility
  refine ⟨max d₀ 4097, le_trans hd₀16 (le_max_left _ _), ?_⟩
  intro d hd L R hN M_sites i₀ j₀ P hP hPun hProw hspan
  have hd_d0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd16 : 16 ≤ d := le_trans hd₀16 hd_d0
  have hK8 : 8 ≤ K_of_d d :=
    le_of_lt (K_of_d_gt_of_pow4_lt (show 8 ^ 4 < d by have := le_trans (le_max_right d₀ 4097) hd; omega))
  obtain ⟨hscale_box, h9K2, halpha_pos, halpha_le, halpha_t, hfeas⟩ := hfeas_all d hd_d0
  exact concrete_two_point_at_d hd16 hscale_box h9K2 halpha_pos halpha_le halpha_t hfeas hK8
    hN M_sites i₀ j₀ P hP hPun hProw hspan

end
end Paper.Seeded.LocalEstimateConcrete
