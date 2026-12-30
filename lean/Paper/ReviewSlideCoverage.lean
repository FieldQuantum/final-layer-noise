import Paper.ReviewSlideRect

/-!
# Coverage and size of variable-width rectangles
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

theorem non_artificial_cell_far_from_artSides {L d K r0 r1 c0 c1 : ℕ}
    (hd : 4 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    {u : Point}
    (huV : u ∈ Icc r0 r1 ×ˢ Icc c0 c1)
    (hu_nonart : u ∉ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1))
    {x : Site L} (hx : x ∈ cellSites L d K u) :
    farFrom (artSides (physRect L d K r0 r1 c0 c1)) 4 x := by
  set M := count L d K * K
  set x0 := axisStart L M r0; set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0; set y1 := axisStart L M (c1 + 1) - 1
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hK hN
  have hV_box : physRect L d K r0 r1 c0 c1 = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hK hN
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
  rw [cellSites_eq_boxSites (by omega : 1 ≤ d) hK hN u] at hx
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
by some terminal gate `k` of `G` in `circuitEdges L d` -/
theorem non_artificial_cell_touched {L d K r0 r1 c0 c1 : ℕ}
    (hd : 4 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (A_star : Finset (Site L)) {u : Point}
    (huV : u ∈ Icc r0 r1 ×ˢ Icc c0 c1)
    (hu_nonart : u ∉ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1))
    {x : Site L} (hx : x ∈ cellSites L d K u) :
    ∃ k : Fin (circuitEdges L d).length,
      inTerminalG (physRect L d K r0 r1 c0 c1)
        (Pstar (physRect L d K r0 r1 c0 c1) A_star d) d (gateLayer L d k) ((circuitEdges L d).get k) ∧
      (((circuitEdges L d).get k).1 = x ∨ ((circuitEdges L d).get k).2 = x) := by
  set M := count L d K * K
  set x0 := axisStart L M r0; set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0; set y1 := axisStart L M (c1 + 1) - 1
  set V := physRect L d K r0 r1 c0 c1
  set P_star := Pstar V A_star d
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hK hN
  have hV_box : V = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hK hN
  have hx1_gt : x0 + 1 ≤ x1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0, x1]; omega
  have hx1L : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hxV : x ∈ V := by
    dsimp only [V]; rw [physRect_eq_biUnion_cells (by omega) hK hN]
    exact mem_biUnion.mpr ⟨u, huV, hx⟩
  have hfar_art : farFrom (artSides V) 4 x :=
    non_artificial_cell_far_from_artSides hd hK hN hr hc hrM hcM huV hu_nonart hx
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
/-- Exact list of cell occupancy tests on `R_cells` enforcing membership in `A_pat`. -/
def cellTestList (L d K : ℕ) (M_sites : Finset (Site L)) (R_cells A_pat : Finset Point) :
    List (Finset {x : Site L // x ∈ M_sites} × Bool) :=
  R_cells.toList.map fun c =>
    (univ.filter fun x : {x : Site L // x ∈ M_sites} => siteCell L d K x.1 = c, decide (c ∈ A_pat))

theorem cellTestList_length (L d K : ℕ) (M_sites : Finset (Site L)) (R_cells A_pat : Finset Point) :
    (cellTestList L d K M_sites R_cells A_pat).length = R_cells.card := by
  simp [cellTestList]

/-- Exact closed-form evaluation of `cellTests m (cellTestList L d K M_sites R_cells A_pat)` -/
theorem cellTests_eval_iff {Ω : Type*} (L d K : ℕ) (M_sites : Finset (Site L))
    (m : Ω → Finset {x : Site L // x ∈ M_sites} → ℝ)
    (R_cells A_pat : Finset Point) (u : Ω) (S : Finset {x : Site L // x ∈ M_sites}) :
    cellTests m (cellTestList L d K M_sites R_cells A_pat) u S =
      if ∀ c ∈ R_cells, (∃ x ∈ S, siteCell L d K x.1 = c) ↔ c ∈ A_pat then m u S else 0 := by
  have hlist : ∀ (cs : List Point),
      cellTests m (cs.map fun c =>
        (univ.filter fun x : {x : Site L // x ∈ M_sites} => siteCell L d K x.1 = c, decide (c ∈ A_pat))) u S =
      if ∀ c ∈ cs, (∃ x ∈ S, siteCell L d K x.1 = c) ↔ c ∈ A_pat then m u S else 0 := by
    intro cs
    induction cs with
    | nil => simp [cellTests]
    | cons c cs ih =>
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      let C_set : Finset {x : Site L // x ∈ M_sites} := univ.filter fun x => siteCell L d K x.1 = c
      change cellTests m ((C_set, decide (c ∈ A_pat)) ::
          cs.map fun c' => (univ.filter fun x : {x : Site L // x ∈ M_sites} => siteCell L d K x.1 = c', decide (c' ∈ A_pat))) u S = _
      by_cases hc : c ∈ A_pat
      · have hdec : decide (c ∈ A_pat) = true := decide_eq_true hc
        rw [hdec]
        simp only [cellTests, onCell, scaleCoeff, ih]
        have hdisj : ¬ Disjoint C_set S ↔ ∃ x ∈ S, siteCell L d K x.1 = c := by
          rw [Finset.not_disjoint_iff]
          constructor
          · rintro ⟨x, hx1, hx2⟩; exact ⟨x, hx2, (mem_filter.mp hx1).2⟩
          · rintro ⟨x, hxS, hxc⟩; exact ⟨x, mem_filter.mpr ⟨mem_univ x, hxc⟩, hxS⟩
        by_cases h1 : Disjoint C_set S
        · have hno : ¬ ∃ x ∈ S, siteCell L d K x.1 = c := fun h => (hdisj.mpr h) h1
          rw [if_pos h1, mul_zero, if_neg (fun h => hno (h.1.mpr hc))]
        · have hyes : ∃ x ∈ S, siteCell L d K x.1 = c := hdisj.mp h1
          rw [if_neg h1, mul_one]
          by_cases h2 : ∀ c' ∈ cs, (∃ x ∈ S, siteCell L d K x.1 = c') ↔ c' ∈ A_pat
          · rw [if_pos h2, if_pos ⟨⟨fun _ => hc, fun _ => hyes⟩, h2⟩]
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
      · have hdec : decide (c ∈ A_pat) = false := decide_eq_false hc
        rw [hdec]
        simp only [cellTests, offCell, scaleCoeff, ih]
        have hdisj : Disjoint C_set S ↔ ¬ ∃ x ∈ S, siteCell L d K x.1 = c := by
          rw [Finset.disjoint_left]
          constructor
          · rintro hd ⟨x, hxS, hxc⟩; exact hd (mem_filter.mpr ⟨mem_univ x, hxc⟩) hxS
          · intro hno x hx1 hxS; exact hno ⟨x, hxS, (mem_filter.mp hx1).2⟩
        by_cases h1 : Disjoint C_set S
        · have hno : ¬ ∃ x ∈ S, siteCell L d K x.1 = c := hdisj.mp h1
          rw [if_pos h1, mul_one]
          by_cases h2 : ∀ c' ∈ cs, (∃ x ∈ S, siteCell L d K x.1 = c') ↔ c' ∈ A_pat
          · rw [if_pos h2, if_pos ⟨⟨fun h => absurd h hno, fun h => absurd h hc⟩, h2⟩]
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
        · have hyes : ∃ x ∈ S, siteCell L d K x.1 = c := Classical.byContradiction fun hno => h1 (hdisj.mpr hno)
          rw [if_neg h1, mul_zero, if_neg (fun h => hc (h.1.mp hyes))]
  simpa only [cellTestList, Finset.mem_toList] using hlist R_cells.toList
/-- Helper: physical rectangle cardinality bound `(physRect L d K r0 r1 c0 c1).card ≤ (120 * d * K)^2`
whenever `r1 - r0 + 1 ≤ 3 * K` and `c1 - c0 + 1 ≤ 3 * K` -/
theorem physRect_card_le_120 {L d K r0 r1 c0 c1 : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (hr3 : r1 - r0 + 1 ≤ 3 * K) (hc3 : c1 - c0 + 1 ≤ 3 * K) :
    (physRect L d K r0 r1 c0 c1).card ≤ (120 * d * K) ^ 2 := by
  set M := count L d K * K
  set x0 := axisStart L M r0; set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0; set y1 := axisStart L M (c1 + 1) - 1
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  rw [physRect_eq_boxSites hd hK hN]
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

end
end Paper.ReviewSlide
