import Unconditional.BackwardWitness
import Unconditional.LayerBoxes

/-! Establishes the explicit depth threshold `depthThreshold : ℕ`, combines
`rect_forward_schedule` and `rect_backward_paths` into `defectRect_boxSchedule`
for every `DefectRect`, and builds `concrete_layerBoxes : LayerBoxes` for
arbitrary finite subsets `Y ⊆ Site L`. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

/-- Explicit absolute depth threshold above which `BoxSchedule.depth` holds
uniformly for all grid sizes `L ≥ 20 * d * blockSide d` and all defect rectangles. -/
def depthThreshold : ℕ := (10 ^ 32) ^ 4

theorem depthThreshold_ge_four : 4 ≤ depthThreshold := by
  unfold depthThreshold; norm_num

theorem depthThreshold_ge_one : 1 ≤ depthThreshold := by
  unfold depthThreshold; norm_num

theorem layerEndpoint_mono_budget {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} {C₁ C₂ r : ℕ} {loss : ℝ}
    (h : LayerEndpoint ν g C₁ r loss) (hC : C₁ ≤ C₂) :
    LayerEndpoint ν g C₂ r loss := by
  cases h with
  | records h hc xs hx hi hg hd layers =>
    exact LayerEndpoint.records h hc xs (hx.trans hC) hi hg hd layers

private theorem biUnion_cellSites_eq_cellRect {L d ax bx ay by_ : ℕ}
    (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d) :
    (boxCells ax bx ay by_).biUnion (cellSites L d) = cellRect L d ax bx ay by_ := by
  ext x; simp only [mem_biUnion, boxCells, mem_product, mem_Ico, cellSites, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨c, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    have hxc : x ∈ cellRect L d (siteCell L d x).1 ((siteCell L d x).1 + 1)
        (siteCell L d x).2 ((siteCell L d x).2 + 1) := by
      rw [← cellSites_eq_cellRect]; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hxr := (mem_cellRect_iff hd hL (by omega) (by omega) x).mp hxc
    exact (mem_cellRect_iff hd hL hbx hby x).mpr
      ⟨(partStart_mono h1).trans hxr.1, hxr.2.1.trans_le (partStart_mono h2),
       (partStart_mono h3).trans hxr.2.2.1, hxr.2.2.2.trans_le (partStart_mono h4)⟩
  · intro hx
    have hxr := (mem_cellRect_iff hd hL hbx hby x).mp hx
    have hxc : x ∈ cellRect L d (siteCell L d x).1 ((siteCell L d x).1 + 1)
        (siteCell L d x).2 ((siteCell L d x).2 + 1) := by
      rw [← cellSites_eq_cellRect]; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hcm := siteCell_mem_grid hd hL x
    obtain ⟨hcx_lt, hcy_lt⟩ := grid_mem.mp hcm
    have hxs := (mem_cellRect_iff hd hL (by omega) (by omega) x).mp hxc
    refine ⟨siteCell L d x, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    · exact Classical.byContradiction fun hlt => by
        have := partStart_mono (L := L) (M := numCells L d) (show (siteCell L d x).1 + 1 ≤ ax by omega)
        omega
    · exact Classical.byContradiction fun hge => by
        have := partStart_mono (L := L) (M := numCells L d) (show bx ≤ (siteCell L d x).1 by omega)
        omega
    · exact Classical.byContradiction fun hlt => by
        have := partStart_mono (L := L) (M := numCells L d) (show (siteCell L d x).2 + 1 ≤ ay by omega)
        omega
    · exact Classical.byContradiction fun hge => by
        have := partStart_mono (L := L) (M := numCells L d) (show by_ ≤ (siteCell L d x).2 by omega)
        omega

theorem blockSide_ge_of_depthThreshold {d : ℕ} (hd : depthThreshold ≤ d) :
    10 ^ 32 ≤ blockSide d :=
  Classical.byContradiction fun hlt => by
    have h1 : blockSide d ≤ 10 ^ 32 - 1 := by omega
    have h2 := Nat.pow_le_pow_left h1 4
    have h3 := blockSide_pow_ge d
    have h4 : (10 ^ 32 - 1) ^ 4 < depthThreshold := by unfold depthThreshold; norm_num
    omega

set_option maxHeartbeats 600000 in
/-- Combined `BoxSchedule` witness for any `DefectRect` when `d ≥ depthThreshold`. -/
theorem defectRect_boxSchedule {L d : ℕ} (hd : depthThreshold ≤ d)
    (hL : 20 * d * blockSide d ≤ L) {v : Point} {A C : Finset Point}
    (R : DefectRect (numBlocks L d) (blockSide d) v A C) :
    let K := blockSide d
    let M := numCells L d
    let Tocc := if R.copy then A else C
    let rCells := boxCells R.ax R.bx R.ay R.by_
    let Vi := rCells.biUnion (cellSites L d)
    let Ai := (Tocc ∩ rCells).biUnion (cellSites L d)
    let Pi := nearBdy d Vi Ai
    let Ji := rectUntouched L d Vi Pi
    let intOcc := (Tocc ∩ rCells) \ artSideCells M R.ax R.bx R.ay R.by_
    let loss : ℝ := 50 * (3 * (9 * (K : ℝ) ^ 2) + 49)
    Nonempty (BoxSchedule Ji.card (rectSwapMass L d Vi Pi (Ai \ Ji) (intOcc.image (cellSites L d))) loss) := by
  intro K M Tocc rCells Vi Ai Pi Ji intOcc loss
  have hK_big : 10 ^ 32 ≤ K := blockSide_ge_of_depthThreshold hd
  have hd_big : (10 ^ 32) ^ 4 ≤ d := hd
  have hK_pow_ge : d ≤ K ^ 4 := blockSide_pow_ge d
  have hK_pred : (K - 1) ^ 4 < d := blockSide_pred_pow_lt (by omega)
  have hK_pow_le_2d : K ^ 4 ≤ 2 * d := by
    have h1 : 10 ≤ K := by omega
    have h2 : K ^ 4 ≤ 2 * (K - 1) ^ 4 := by
      have hm : K = (K - 1) + 1 := by omega
      set m := K - 1
      have hm9 : 9 ≤ m := by omega
      rw [hm]
      have hm2 : 9 * m ≤ m ^ 2 := by nlinarith only [hm9]
      have hm3 : 9 * m ^ 2 ≤ m ^ 3 := by
        have := Nat.mul_le_mul_right m hm2; nlinarith only [this]
      have hm4 : 9 * m ^ 3 ≤ m ^ 4 := by
        have := Nat.mul_le_mul_right m hm3; nlinarith only [this]
      have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
      omega
    omega
  have hM_eq : M = numBlocks L d * K := rfl
  have hbx : R.bx ≤ M := hM_eq ▸ R.hbx_le
  have hby : R.by_ ≤ M := hM_eq ▸ R.hby_le
  have hVi_eq : Vi = cellRect L d R.ax R.bx R.ay R.by_ :=
    biUnion_cellSites_eq_cellRect (by omega) hL hbx hby
  let occ := Tocc ∩ rCells
  have hocc_sub : occ ⊆ rCells := inter_subset_right
  have hart_sub : artSideCells M R.ax R.bx R.ay R.by_ ⊆ rCells := filter_subset _ _
  have hb_eq : occ ∩ artSideCells M R.ax R.bx R.ay R.by_ =
      Tocc ∩ artSideCells M R.ax R.bx R.ay R.by_ := by
    ext c; simp only [occ, mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hart_sub h.2⟩, h.2⟩⟩
  have hemp_eq : rCells \ occ = rCells \ Tocc := by
    ext c; simp only [occ, mem_sdiff, mem_inter]; tauto
  set k := occ.card
  set b := (occ ∩ artSideCells M R.ax R.bx R.ay R.by_).card
  have hk_pos : 1 ≤ k := R.occ_pos
  have hk_le_K : k ≤ 9 * K ^ 2 := R.occ_le
  have hk_le_18d : k ≤ 18 * d := by
    have h1 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  -- Real-valued asymptotic bounds using `u = (K)^(1/4) = sqrt (sqrt K)`
  have hKr_big : (10 : ℝ) ^ 32 ≤ (K : ℝ) := by exact_mod_cast hK_big
  have hKr_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hdr_big : ((10 : ℝ) ^ 32) ^ 4 ≤ (d : ℝ) := by exact_mod_cast hd_big
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdr_le : (d : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast hK_pow_ge
  have hKr_le_2d : (K : ℝ) ^ 4 ≤ 2 * (d : ℝ) := by exact_mod_cast hK_pow_le_2d
  set s := Real.sqrt (K : ℝ)
  set u := Real.sqrt s
  have hs_sq : s ^ 2 = (K : ℝ) := Real.sq_sqrt hKr_pos.le
  have hs_big : (10 : ℝ) ^ 16 ≤ s := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 16)]
    apply Real.sqrt_le_sqrt; norm_num at hKr_big ⊢; linarith
  have hu_sq : u ^ 2 = s := Real.sq_sqrt (by linarith)
  have hu_big : (10 : ℝ) ^ 8 ≤ u := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 8)]
    apply Real.sqrt_le_sqrt; norm_num at hs_big ⊢; linarith
  have hu_pos : (0 : ℝ) < u := by linarith
  have hu_pow4 : u ^ 4 = (K : ℝ) := by calc u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = s ^ 2 := by rw [hu_sq]
    _ = (K : ℝ) := hs_sq
  have hlogK_le : log (K : ℝ) ≤ 4 * u := by
    rw [← hu_pow4, log_pow]; norm_num only [Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos hu_pos]
  have hlogd_le : log (d : ℝ) ≤ 16 * u := by
    calc log (d : ℝ) ≤ log ((K : ℝ) ^ 4) := log_le_log hdr_pos hdr_le
      _ = 4 * log (K : ℝ) := by rw [log_pow]; norm_num
      _ ≤ 16 * u := by linarith
  have hlogd_ge_one : (1 : ℝ) ≤ log (d : ℝ) := by
    have he3 : exp 1 ≤ (d : ℝ) := by
      have h1 : (1 : ℝ) / 2 ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : exp (1 / 2) ≤ 2 := by
        rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at h1; linarith
      have h3 : exp 1 = exp (1 / 2) * exp (1 / 2) := by rw [← exp_add]; norm_num
      have h4 : exp 1 ≤ 4 := by nlinarith only [h2, h3, exp_pos (1 / 2 : ℝ)]
      linarith only [h4, hdr_big]
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log (d : ℝ) := log_le_log (exp_pos 1) he3
  have hlog54_ge : (1 / 5 : ℝ) ≤ log (5 / 4 : ℝ) := by
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    linarith
  -- Boundary-to-occupied ratio: `b * u^3 ≤ 1200 * k`
  have hb_ratio : (b : ℝ) / (k : ℝ) ≤ 1200 * u / (K : ℝ) := by
    have hr : (b : ℝ) / (k : ℝ) ≤ max (1200 / (K : ℝ)) (log (9 * (K : ℝ) ^ 2) / ((K / 4 : ℕ) : ℝ)) := by
      simpa only [b, k, hb_eq, Tocc, rCells, occ, M, K] using R.ratio_le
    apply hr.trans (max_le _ _)
    · apply div_le_div_of_nonneg_right _ hKr_pos.le
      linarith only [hu_big]
    · have hK4 : (K : ℝ) ≤ 5 * ((K / 4 : ℕ) : ℝ) := by
        have : K ≤ 5 * (K / 4) := by omega
        exact_mod_cast this
      have hK4_pos : (0 : ℝ) < ((K / 4 : ℕ) : ℝ) := by linarith only [hK4, hKr_pos]
      have hlog9 : log (9 * (K : ℝ) ^ 2) ≤ 12 * u := by
        have h1 : 9 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
          have : (9 : ℝ) ≤ (K : ℝ) := by linarith only [hKr_big]
          calc 9 * (K : ℝ) ^ 2 ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = (K : ℝ) ^ 3 := by ring
        calc log (9 * (K : ℝ) ^ 2) ≤ log ((K : ℝ) ^ 3) := log_le_log (by positivity) h1
          _ = 3 * log (K : ℝ) := by rw [log_pow]; norm_num
          _ ≤ 12 * u := by linarith only [hlogK_le]
      rw [div_le_div_iff₀ hK4_pos hKr_pos]
      nlinarith only [hlog9, hK4, hu_pos, hK4_pos]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hbu3 : (b : ℝ) * u ^ 3 ≤ 1200 * (k : ℝ) := by
    rw [div_le_div_iff₀ hk_pos_r hKr_pos, ← hu_pow4] at hb_ratio
    have h1 : (b : ℝ) * u ^ 3 * u ≤ 1200 * (k : ℝ) * u := by linarith only [hb_ratio]
    exact le_of_mul_le_mul_right h1 hu_pos
  have hk_b : 2 * b ≤ k := by
    have h1 : 2 * (b : ℝ) ≤ (k : ℝ) := by
      have hu3 : (2400 : ℝ) ≤ u ^ 3 :=
        (by norm_num : (2400 : ℝ) ≤ (10 ^ 8 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hu_big 3)
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith only [hu3, hbu3, hb_nn]
    exact_mod_cast h1
  -- Forward schedule with `t := 12 * log d`
  let t : ℝ := 12 * log (d : ℝ)
  have ht_ge : 1 ≤ t := by dsimp [t]; linarith
  have hK_le_d : (K : ℝ) ≤ (d : ℝ) := by
    have hK2 : (K : ℝ) * (K : ℝ) ≥ 10 ^ 32 * (K : ℝ) := mul_le_mul_of_nonneg_right hKr_big hKr_pos.le
    have hK4 : (K : ℝ) ^ 4 = ((K : ℝ) * (K : ℝ)) * ((K : ℝ) * (K : ℝ)) := by ring
    have hge2 : 2 * (K : ℝ) ≤ (K : ℝ) ^ 4 := by
      calc 2 * (K : ℝ) ≤ 10 ^ 32 * (K : ℝ) := by linarith
        _ ≤ (K : ℝ) * (K : ℝ) := hK2
        _ = ((K : ℝ) * (K : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((K : ℝ) * (K : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hKr_big, hK2]) (by positivity)
        _ = (K : ℝ) ^ 4 := hK4.symm
    linarith only [hge2, hKr_le_2d]
  have hinit_le_d12 : 2 * ((120 * d * K : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 12 := by
    have h1 : ((120 * d * K : ℕ) : ℝ) = 120 * (d : ℝ) * (K : ℝ) := by push_cast; ring
    rw [h1]
    have hd2 : (1 : ℝ) ≤ (d : ℝ) := by linarith
    have h120 : (2 * 120 ^ 2 : ℝ) ≤ (d : ℝ) ^ 8 := by
      have : (2 * 120 ^ 2 : ℝ) ≤ (d : ℝ) := by linarith
      calc (2 * 120 ^ 2 : ℝ) ≤ (d : ℝ) ^ 1 := by simpa using this
        _ ≤ (d : ℝ) ^ 8 := pow_le_pow_right₀ hd2 (by decide)
    have hdk : (d : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
      have hsq : (K : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hKr_pos.le hK_le_d 2
      calc (d : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (d : ℝ) ^ 4 := by ring
    calc 2 * (120 * (d : ℝ) * (K : ℝ)) ^ 2
        = (2 * 120 ^ 2) * ((d : ℝ) ^ 2 * (K : ℝ) ^ 2) := by ring
      _ ≤ (d : ℝ) ^ 8 * (d : ℝ) ^ 4 := mul_le_mul h120 hdk (by positivity) (by positivity)
      _ = (d : ℝ) ^ 12 := by ring
  have ht_exp : 2 * ((120 * d * K : ℕ) : ℝ) ^ 2 * exp (-t) ≤ 1 := by
    have he : exp (-t) = ((d : ℝ) ^ 12)⁻¹ := by
      rw [show -t = -(((12 : ℕ) : ℝ) * log (d : ℝ)) by dsimp [t],
        exp_neg, exp_nat_mul, exp_log hdr_pos]
    rw [he]
    calc 2 * ((120 * d * K : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 12)⁻¹
        ≤ (d : ℝ) ^ 12 * ((d : ℝ) ^ 12)⁻¹ := mul_le_mul_of_nonneg_right hinit_le_d12 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hAi_sub : Ai \ Ji ⊆ Vi := sdiff_subset.trans fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hxc⟩
  have hsched_fwd := rect_forward_schedule (by omega) hL R.hx_lt R.hy_lt hbx hby R.hx_side R.hy_side
    occ hocc_sub (Ai \ Ji) (hVi_eq ▸ hAi_sub) t ht_ge ht_exp
  dsimp only at hsched_fwd
  rw [← hVi_eq] at hsched_fwd
  obtain ⟨sfwd, hfwd_cost⟩ := hsched_fwd
  have hsched_bwd := rect_backward_paths (by omega) hL R.hx_lt R.hy_lt hbx hby
    occ hocc_sub hk_b (hemp_eq ▸ R.emp_ge) hk_le_18d (Ai \ Ji) sdiff_subset
  dsimp only at hsched_bwd
  rw [← hVi_eq] at hsched_bwd
  obtain ⟨sbwd, hbwd_n, hbwd_k⟩ := hsched_bwd
  -- Verify `BoxSchedule.depth`
  let α : ℝ := (log (5 / 4) / 8) / t
  let B : ℝ := 5600 * (b : ℝ) * (d : ℝ) + 2 * α
  let groups : ℕ := (d - d / 2) / 4
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_ge : (1 : ℝ) / (480 * log (d : ℝ)) ≤ α := by
    dsimp [α, t]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hlog54_ge, hlogd_ge_one]
  have hgrp_ge : (d : ℝ) ≤ 10 * (groups : ℝ) := by
    have : d ≤ 10 * ((d - d / 2) / 4) := by omega
    exact_mod_cast this
  have hinit_decay : exp (-α * (groups : ℝ)) * ((120 * d * K : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have hlog_in : ((120 * d * K : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 12 := by
      have hnn : (0 : ℝ) ≤ ((120 * d * K : ℕ) : ℝ) ^ 2 := sq_nonneg _
      linarith only [hinit_le_d12, hnn]
    have hstep : 12 * log (d : ℝ) ≤ α * (groups : ℝ) := by
      have h1 : (log (d : ℝ)) ^ 2 ≤ 256 * s := by
        calc (log (d : ℝ)) ^ 2 ≤ (16 * u) ^ 2 := pow_le_pow_left₀ (by linarith only [hlogd_ge_one]) hlogd_le 2
          _ = 256 * u ^ 2 := by ring
          _ = 256 * s := by rw [hu_sq]
      have h2 : s ≤ (K : ℝ) := by nlinarith only [hs_sq, hs_big]
      have hK3 : (294912000 : ℝ) ≤ (K : ℝ) ^ 3 :=
        (by norm_num : (294912000 : ℝ) ≤ (10 ^ 32 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hKr_big 3)
      have h5 : 576000 * (log (d : ℝ)) ^ 2 ≤ (d : ℝ) := by
        have ha : 576000 * (log (d : ℝ)) ^ 2 ≤ 147456000 * (K : ℝ) := by linarith only [h1, h2]
        have hb : 294912000 * (K : ℝ) ≤ (K : ℝ) ^ 4 := by
          calc 294912000 * (K : ℝ) ≤ (K : ℝ) ^ 3 * (K : ℝ) := mul_le_mul_of_nonneg_right hK3 hKr_pos.le
            _ = (K : ℝ) ^ 4 := by ring
        linarith only [ha, hb, hKr_le_2d]
      have h4 : 12 * log (d : ℝ) * (480 * log (d : ℝ)) ≤ (groups : ℝ) := by
        have hl1 : 10 * (12 * log (d : ℝ) * (480 * log (d : ℝ))) = 57600 * (log (d : ℝ)) ^ 2 := by ring
        have hl2 : (0 : ℝ) ≤ (log (d : ℝ)) ^ 2 := sq_nonneg _
        linarith only [hl1, hl2, h5, hgrp_ge]
      calc 12 * log (d : ℝ) ≤ (groups : ℝ) / (480 * log (d : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]; exact h4
        _ = (1 / (480 * log (d : ℝ))) * (groups : ℝ) := by ring
        _ ≤ α * (groups : ℝ) := mul_le_mul_of_nonneg_right hα_ge (Nat.cast_nonneg _)
    calc exp (-α * (groups : ℝ)) * ((120 * d * K : ℕ) : ℝ) ^ 2
        ≤ exp (-((12 : ℕ) * log (d : ℝ))) * (d : ℝ) ^ 12 := by
          apply mul_le_mul _ hlog_in (by positivity) (exp_pos _).le
          rw [exp_le_exp, Nat.cast_ofNat]; linarith
      _ = ((d : ℝ) ^ 12)⁻¹ * (d : ℝ) ^ 12 := by rw [exp_neg, exp_nat_mul, exp_log hdr_pos]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hidle_le : (Ji.card : ℝ) * log 2 ≤ 2800 * (b : ℝ) * (d : ℝ) := by
    have hj := rectUntouched_card_le (by omega) hL R.hx_lt R.hy_lt hbx hby occ hocc_sub
    dsimp only at hj; rw [← hVi_eq] at hj
    have hjr : (Ji.card : ℝ) ≤ 2800 * (b : ℝ) * (d : ℝ) := by exact_mod_cast hj
    have hlog2 : log (2 : ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hji_nn : (0 : ℝ) ≤ (Ji.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hjr, hlog2, hji_nn]
  have hBdiv : B / α ≤ 43008000 * u * (b : ℝ) * (d : ℝ) + 2 := by
    have hsplit : B / α = 5600 * (b : ℝ) * (d : ℝ) / α + 2 := by
      dsimp [B]; rw [add_div, mul_div_cancel_right₀ _ hα_pos.ne']
    rw [hsplit]
    have h1 : 1 / α ≤ 480 * log (d : ℝ) := by
      rw [div_le_iff₀ hα_pos]
      have := mul_le_mul_of_nonneg_right hα_ge (by positivity : (0 : ℝ) ≤ 480 * log (d : ℝ))
      rw [one_div_mul_cancel (by positivity), mul_comm] at this; exact this
    have hbd_nn : (0 : ℝ) ≤ 5600 * (b : ℝ) * (d : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hdr_pos.le
    have h2 : 5600 * (b : ℝ) * (d : ℝ) / α ≤ 5600 * (b : ℝ) * (d : ℝ) * (480 * log (d : ℝ)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hbd_nn
    have h3 : 5600 * (b : ℝ) * (d : ℝ) * (480 * log (d : ℝ)) ≤
        5600 * (b : ℝ) * (d : ℝ) * (480 * (16 * u)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogd_le]) hbd_nn
    have h4 : 5600 * (b : ℝ) * (d : ℝ) * (480 * (16 * u)) = 43008000 * u * (b : ℝ) * (d : ℝ) := by ring
    linarith only [h2, h3, h4]
  have hb_part : 2800 * (b : ℝ) * (d : ℝ) + (2800 * (b : ℝ) * (d : ℝ) + 43008000 * u * (b : ℝ) * (d : ℝ)) ≤
      (d : ℝ) * (k : ℝ) / 14400 := by
    have hbd_nn : (0 : ℝ) ≤ (b : ℝ) * (d : ℝ) := mul_nonneg (Nat.cast_nonneg _) hdr_pos.le
    have hu_ge1 : (1 : ℝ) ≤ u := by linarith only [hu_big]
    have hbd_u : (b : ℝ) * (d : ℝ) ≤ (b : ℝ) * (d : ℝ) * u := le_mul_of_one_le_right hbd_nn hu_ge1
    have h1 : 2800 * (b : ℝ) * (d : ℝ) + (2800 * (b : ℝ) * (d : ℝ) + 43008000 * u * (b : ℝ) * (d : ℝ)) ≤
        50000000 * (b : ℝ) * u * (d : ℝ) := by
      have hlhs : 2800 * (b : ℝ) * (d : ℝ) + (2800 * (b : ℝ) * (d : ℝ) + 43008000 * u * (b : ℝ) * (d : ℝ)) =
          5600 * ((b : ℝ) * (d : ℝ)) + 43008000 * ((b : ℝ) * (d : ℝ) * u) := by ring
      have hrhs : 50000000 * (b : ℝ) * u * (d : ℝ) = 50000000 * ((b : ℝ) * (d : ℝ) * u) := by ring
      linarith only [hlhs, hrhs, hbd_u, hbd_nn]
    have h2 : 50000000 * (b : ℝ) * u * (d : ℝ) * u ^ 2 ≤ 60000000000 * (d : ℝ) * (k : ℝ) := by
      have hcomm : 50000000 * (b : ℝ) * u * (d : ℝ) * u ^ 2 = 50000000 * (d : ℝ) * ((b : ℝ) * u ^ 3) := by ring
      have hmul := mul_le_mul_of_nonneg_left hbu3 (by linarith only [hdr_pos] : (0 : ℝ) ≤ 50000000 * (d : ℝ))
      have hrhs : 50000000 * (d : ℝ) * (1200 * (k : ℝ)) = 60000000000 * (d : ℝ) * (k : ℝ) := by ring
      linarith only [hcomm, hmul, hrhs]
    have h3 : (60000000000 * 14400 : ℝ) ≤ u ^ 2 := by rw [hu_sq]; linarith only [hs_big]
    have h4 : 50000000 * (b : ℝ) * u * (d : ℝ) * (60000000000 * 14400) ≤ 60000000000 * (d : ℝ) * (k : ℝ) :=
      (mul_le_mul_of_nonneg_left h3
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hu_pos.le) hdr_pos.le)).trans h2
    linarith only [h1, h4]
  have hloss_part : 3 + 2 * loss ≤ (d : ℝ) * (k : ℝ) / 14400 := by
    have hKsq1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hKr_big])
    have h1 : 3 + 2 * loss ≤ 10000 * (K : ℝ) ^ 2 := by dsimp [loss]; linarith only [hKsq1]
    have h2 : 288000000 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
      have hK2 : (288000000 : ℝ) ≤ (K : ℝ) ^ 2 :=
        (by norm_num : (288000000 : ℝ) ≤ (10 ^ 32 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) hKr_big 2)
      calc 288000000 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
        _ = (K : ℝ) ^ 4 := by ring
    have h3 : 10000 * (K : ℝ) ^ 2 ≤ (d : ℝ) / 14400 := by linarith only [h2, hKr_le_2d]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hdk1 : (d : ℝ) ≤ (d : ℝ) * (k : ℝ) := le_mul_of_one_le_right hdr_pos.le hk1
    linarith only [h1, h3, hdk1]
  have hpen_ge : (d : ℝ) * (k : ℝ) / 7200 ≤ swapPenalty sbwd.n sbwd.k := by
    rw [hbwd_n, hbwd_k, swapPenalty]
    have hn_ge : (d : ℝ) ≤ 10 * ((d / 2 / 4 : ℕ) : ℝ) := by
      have : d ≤ 10 * (d / 2 / 4) := by omega
      exact_mod_cast this
    have h1 : (log (5 / 4) / 144) * ((d / 2 / 4 : ℕ) : ℝ) ≥ (1 / 7200) * (d : ℝ) := by
      have hg_nn : (0 : ℝ) ≤ ((d / 2 / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_right hlog54_ge hg_nn
      linarith only [hm, hn_ge]
    have hm2 := mul_le_mul_of_nonneg_right h1 hk_pos_r.le
    linarith only [hm2]
  refine ⟨{
    Z := ∑ S : Finset (Site L), swapFlow (Ai \ Ji) (rectHeisSeq L d Vi Pi) (termEdgesRange L d Vi Pi (d / 2) d).length S
    forward := sfwd
    backward := sbwd
    depth := by
      rw [hfwd_cost]
      change (Ji.card : ℝ) * log 2 + (2800 * (b : ℝ) * (d : ℝ) +
        (exp (-α * (groups : ℝ)) * ((120 * d * K : ℕ) : ℝ) ^ 2 + B / α)) + 2 * loss ≤ _
      linarith only [hidle_le, hinit_decay, hBdiv, hb_part, hloss_part, hpen_ge]
  }⟩

/-- Concrete `LayerBoxes` record for the `d`-layer 2D Haar circuit at any depth
`d ≥ depthThreshold`, lattice size `L ≥ 20 * d * blockSide d`, subset `Y ⊆ Site L`,
and pair of target sites `i₀, j₀ ∈ Y`. -/
theorem concrete_layerBoxes {L d : ℕ} (hd : depthThreshold ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (Y : Finset (Site L)) (i₀ j₀ : ↥Y) :
    let ν := (circuitMeasure L d).prod (uniformBits ↥Y)
    let m : CircuitSpace L d × (↥Y → Bool) → Finset ↥Y → ℝ :=
      fun u => signedWalsh (marginalBorn Y u.1) u.2
    Nonempty (LayerBoxes ν m i₀ j₀ (numBlocks L d) (defectSet d) Point) := by
  classical
  intro ν m
  set K := blockSide d
  set N := numBlocks L d
  set M := numCells L d
  have hd1 : 1 ≤ d := (show 1 ≤ depthThreshold by unfold depthThreshold; norm_num).trans hd
  have hd4 : 4 ≤ d := (show 4 ≤ depthThreshold by unfold depthThreshold; norm_num).trans hd
  have hK_big : 10 ^ 32 ≤ K := blockSide_ge_of_depthThreshold hd
  have hN_pos : 1 ≤ N := numBlocks_pos hd1 hL
  have hM_eq : M = N * K := rfl
  let lim : ℕ := 9 * K ^ 2
  let loss : ℝ := 50 * (3 * (lim : ℝ) + 49)
  refine ⟨{
    limit := lim
    loss := loss
    scale := le_rfl
    inside := fun A => defectSet_subset d A
    localize := fun W hW => by
      let U := nbhdCells N K W
      let F : Finset ↥Y → Finset Point := fun S => (S.image fun i => siteCell L d i.1) ∩ U
      let J : Finset Point → Prop := fun T => ∀ v ∈ W, isDefectBlock N K T v
      refine ⟨F, U, J, nbhdCells_card_le N K W, fun _ => inter_subset_right,
        fun A C => defectSet_localize_iff W hW A C, fun A hAU C hCU hAC => ?_⟩
      -- Choose a deterministic `DefectRect` for every `v ∈ W`
      let rect : ∀ v : ↥W, DefectRect N K v.1 A C :=
        fun v => Classical.choice (exists_defectRect hN_pos (by omega) (hAC v.1 v.2))
      let assignA : Labels := W.filter fun v => if hv : v ∈ W then (rect ⟨v, hv⟩).copy = true else False
      refine ⟨assignA, fun T hTW hTsep => ?_⟩
      -- Helper that feeds a subset `Q ⊆ T` (with all rectangles having `copy = cp`) into `terminal_layer_endpoint`
      have mkEnd : ∀ (Q : Labels) (hQT : Q ⊆ T) (cp : Bool),
          (∀ v : ↥Q, (rect ⟨v.1, hTW (hQT v.2)⟩).copy = cp) →
          let Tocc := if cp then A else C
          ∀ (s : Finset ↥Y → ℝ),
            (s = (fun _ => 1) ∨ s = walshSign j₀ ∨ s = walshSign i₀ ∨
              s = fun S => walshSign i₀ S * walshSign j₀ S) →
            LayerEndpoint ν (value m F Tocc s) (lim * W.card) Q.card loss := by
        intro Q hQT cp hcp Tocc s hs
        let eqv : Fin Q.card ≃ ↥Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
        let Rv : ∀ i : Fin Q.card, DefectRect N K (eqv i).1 A C :=
          fun i => rect ⟨(eqv i).1, hTW (hQT (eqv i).2)⟩
        let rCells : Fin Q.card → Finset Point := fun i => boxCells (Rv i).ax (Rv i).bx (Rv i).ay (Rv i).by_
        let iOcc : Fin Q.card → Finset Point := fun i =>
          (Tocc ∩ rCells i) \ artSideCells M (Rv i).ax (Rv i).bx (Rv i).ay (Rv i).by_
        refine layerEndpoint_mono_budget (terminal_layer_endpoint Y U Tocc i₀ j₀ loss s hs
          (by cases cp <;> assumption) rCells iOcc ?_ ?_ ?_ ?_ ?_ ?_) (nbhdCells_card_le N K W)
        · intro i c hc
          have hnb := (Rv i).in_nbhd c hc
          refine mem_biUnion.mpr ⟨(eqv i).1, hTW (hQT (eqv i).2),
            mem_biUnion.mpr ⟨(c.1 / K, c.2 / K), hnb, (mem_blockCellsK_iff (by omega) _ _).mpr rfl⟩⟩
        · intro i c hc
          obtain ⟨hcx, hcy⟩ := mem_product.mp hc; rw [mem_Ico] at hcx hcy
          exact cellSites_nonempty hd1 hL (grid_mem.mpr ⟨by
            have h1 : (Rv i).bx ≤ numCells L d := (Rv i).hbx_le; omega, by
            have h2 : (Rv i).by_ ≤ numCells L d := (Rv i).hby_le; omega⟩)
        · intro i; exact sdiff_subset
        · intro i j hij x hx y hy
          obtain ⟨cx, hcx, hxx⟩ := mem_biUnion.mp hx
          obtain ⟨cy, hcy, hyy⟩ := mem_biUnion.mp hy
          have hscx : siteCell L d x = cx := (mem_filter.mp hxx).2
          have hscy : siteCell L d y = cy := (mem_filter.mp hyy).2
          have hne_v : (eqv i).1 ≠ (eqv j).1 := fun h => hij (eqv.injective (Subtype.ext h))
          exact separated_blocks_siteDist hd1 hL
            (hTsep (eqv i).1 (hQT (eqv i).2) (eqv j).1 (hQT (eqv j).2) hne_v)
            (by rw [show siteBlock L d x = (cx.1 / K, cx.2 / K) by rw [← hscx]; rfl]; exact (Rv i).in_nbhd cx hcx)
            (by rw [show siteBlock L d y = (cy.1 / K, cy.2 / K) by rw [← hscy]; rfl]; exact (Rv j).in_nbhd cy hcy)
        · intro i c hc
          have hbx_i : (Rv i).bx ≤ numCells L d := (Rv i).hbx_le
          have hby_i : (Rv i).by_ ≤ numCells L d := (Rv i).hby_le
          have hVi : (rCells i).biUnion (cellSites L d) = cellRect L d (Rv i).ax (Rv i).bx (Rv i).ay (Rv i).by_ :=
            biUnion_cellSites_eq_cellRect hd1 hL hbx_i hby_i
          dsimp only; rw [hVi]
          exact interior_cell_disjoint_untouched hd4 hL (Rv i).hx_lt (Rv i).hy_lt hbx_i hby_i
            (mem_inter.mp (mem_sdiff.mp hc).1).2 (mem_sdiff.mp hc).2 _
        · intro i
          have hbs := Classical.choice (defectRect_boxSchedule hd hL (Rv i))
          have hcpi : (if (Rv i).copy then A else C) = Tocc := by
            dsimp only [Tocc]; rw [hcp (eqv i)]
          have hloss_eq : 50 * (3 * (9 * (K : ℝ) ^ 2) + 49) = loss := by
            dsimp only [loss, lim]; push_cast; ring
          simpa only [rCells, iOcc, hcpi, hloss_eq, M, K] using hbs
      have hA_end := mkEnd (T ∩ assignA) inter_subset_left true (fun v => by
        have h := (mem_filter.mp (mem_inter.mp v.2).2).2
        simpa [hTW (mem_inter.mp v.2).1] using h)
      have hC_end := mkEnd (T \ assignA) sdiff_subset false (fun v => by
        obtain ⟨hvT, hvn⟩ := mem_sdiff.mp v.2
        have hvW := hTW hvT
        have h : ¬ (rect ⟨v.1, hvW⟩).copy = true := fun ht =>
          hvn (mem_filter.mpr ⟨hvW, by simp [hvW, ht]⟩)
        cases hc : (rect ⟨v.1, hvW⟩).copy
        · rfl
        · exact absurd hc h)
      exact ⟨hA_end _ (Or.inl rfl), hA_end _ (Or.inr (Or.inl rfl)),
        hC_end _ (Or.inr (Or.inr (Or.inl rfl))), hC_end _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  }⟩

end
end FinalLayer.Repaired
