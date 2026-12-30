import Paper.ReviewSlideRound

/-!
# The forward collision bound for variable block width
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

private theorem toFinset_toList' {α : Type*} [DecidableEq α] (s : Finset α) :
    s.toList.toFinset = s := by
  ext x
  simp

/-- **Concrete Forward `StrictSchedule Z_*`:**
Constructs an explicit `StrictSchedule Z_*` on `V = boxSites L x0 x1 y0 y1` with
`(d - t₀) / 4` complete 4-layer groups in physical layers `t₀ .. d - 1` (`t₀ = d / 2`)
and proves `strictForwardCost (strictScheduleForward sched) ≤ forwardCostBound b d K` -/
theorem concrete_forward_schedule {L x0 x1 y0 y1 d b K : ℕ}
    (hd : 16 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hsize : (boxSites L x0 x1 y0 y1).card ≤ (120 * d * K) ^ 2)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (hscale : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d)
    (U_pts : Labels) (hU : U_pts ⊆ (boxSites L x0 x1 y0 y1).image siteToPoint) :
    let V := boxSites L x0 x1 y0 y1
    let V_pts := V.image siteToPoint
    let t₀ := d / 2
    let fwdHi := forwardLayersPts V P_star d t₀ (d - t₀)
    let Z_star := ∑ R ∈ V_pts.powerset, flowList V_pts fwdHi.reverse (seedPts V_pts U_pts) R
    ∃ sched : StrictSchedule Z_star,
      sched.α = forwardAlpha d ∧ sched.groups = (d - d/2)/4 ∧
      strictForwardCost (strictScheduleForward sched) ≤ forwardCostBound b d K := by
  intro V V_pts t₀ fwdHi Z_star
  let g_fwd := (d - t₀) / 4
  let reg (j : ℕ) : Labels := (growRegion V P_star d (t₀ + 4 * j)).image siteToPoint
  let fourEdges (j : ℕ) : List Edge :=
    (List.finRange 4).flatMap fun r =>
      (matchingEdges L ⟨(t₀ + 4 * j + r.1) % 4, Nat.mod_lt _ (by decide)⟩).filterMap fun e =>
        if inTerminalG V P_star d (t₀ + 4 * j + r.1) e then some (siteToPoint e.1, siteToPoint e.2)
        else none
  have hfour_eq : ∀ j, fourEdges j = forwardLayersPts V P_star d (t₀ + 4 * j) 4 := fun j => by
    unfold fourEdges forwardLayersPts layerEdgesPts
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange, List.ofFn_succ,
      List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.append_assoc]
  let law (j : ℕ) : SwapLaw := fun f =>
    grow (reg j).toList (evalList (forwardLayersPts V P_star d t₀ (4 * j)) f) ∅
  have hreg_mono : ∀ j₁ j₂, j₁ ≤ j₂ → reg j₁ ⊆ reg j₂ := fun j₁ j₂ hle p hp => by
    rcases mem_image.mp hp with ⟨x, hxG, rfl⟩
    have ⟨hxV, hfar⟩ := mem_filter.mp hxG
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hxV, farFrom_mono hfar (by omega)⟩)
  have hreg_sub_V : ∀ j, reg j ⊆ V_pts := fun j p hp => by
    rcases mem_image.mp hp with ⟨x, hxG, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mp hxG).1
  have hgen : ∀ j, Generated (reg j) (law j) := fun j => by
    have h0 : Generated (reg j) (fun f => grow (reg j).toList f ∅) := by
      have hg := generated_grow Generated.start (reg j).toList (reg j).nodup_toList (by simp)
      simpa only [Finset.empty_union, toFinset_toList'] using hg
    refine generated_evalList h0 _ fun e he => ?_
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    have hk_lt : k < 4 * j := List.mem_range.mp hk
    exact layerEdgesPts_in_growRegion (by omega) hek
  have hlaw_step : ∀ j (r : StrictRound (reg j)),
      r.xs = (reg (j + 1) \ reg j).toList →
      r.g = (fourEdges j).length →
      (∀ t : Fin (fourEdges j).length, r.e t.1 = (fourEdges j).get t) →
      law (j + 1) = strictExtendLaw r (law j) := by
    intro j r hxs hg he_fn
    funext f
    unfold strictExtendLaw law
    have hprop_eq : propagate r.e r.g f = evalList (fourEdges j) f := by
      have heq : propagate r.e r.g f = propagate (listEdgeFn (fourEdges j)) (fourEdges j).length f := by
        rw [hg]
        suffices ∀ (k : ℕ) (hk : k ≤ (fourEdges j).length) (g : TestFn),
            propagate r.e k g = propagate (listEdgeFn (fourEdges j)) k g from
          this (fourEdges j).length le_rfl f
        intro k
        induction k with
        | zero => intro _ g; rfl
        | succ k ih =>
          intro hk g
          have hlt : k < (fourEdges j).length := Nat.lt_of_succ_le hk
          rw [propagate, propagate, he_fn ⟨k, hlt⟩]
          simp only [listEdgeFn, hlt, ↓reduceDIte]
          exact ih (Nat.le_of_succ_le hk) _
      rw [heq, propagate_eq_evalList]
    rw [hprop_eq]
    have hdisj_es : ∀ x ∈ r.xs, ∀ e ∈ forwardLayersPts V P_star d t₀ (4 * j),
        x ≠ e.1 ∧ x ≠ e.2 := by
      intro x hx e he
      rw [hxs, Finset.mem_toList] at hx
      have hx_not : x ∉ reg j := (mem_sdiff.mp hx).2
      rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
      have hke := layerEdgesPts_in_growRegion (s := t₀ + 4 * j) (by have := List.mem_range.mp hk; omega) hek
      exact ⟨fun h => hx_not (h ▸ hke.1), fun h => hx_not (h ▸ hke.2.1)⟩
    have hcomm := funext fun S => grow_comm_evalList hdisj_es (evalList (fourEdges j) f) S
    rw [← hcomm, ← grow_append, ← evalList_append]
    have hsub : reg j ⊆ reg (j + 1) := hreg_mono j (j + 1) (by omega)
    have hnd_app : ((reg j).toList ++ r.xs).Nodup := by
      rw [List.nodup_append]
      refine ⟨(reg j).nodup_toList, hxs ▸ (reg (j + 1) \ reg j).nodup_toList, fun x hx1 hx2 => ?_⟩
      rw [hxs, Finset.mem_toList] at hx2
      exact (mem_sdiff.mp hx2).2 (Finset.mem_toList.mp hx1)
    have htoFin : ((reg j).toList ++ r.xs).toFinset = reg (j + 1) := by
      rw [List.toFinset_append, toFinset_toList', hxs, toFinset_toList',
        Finset.union_sdiff_of_subset hsub]
    have hgrow_eq := grow_nodup_congr (reg (j + 1)).nodup_toList hnd_app
      (by rw [toFinset_toList', htoFin])
      (evalList (forwardLayersPts V P_star d t₀ (4 * j) ++ fourEdges j) f) ∅ (by simp)
    have hlayers : forwardLayersPts V P_star d t₀ (4 * (j + 1)) =
        forwardLayersPts V P_star d t₀ (4 * j) ++ fourEdges j := by
      rw [hfour_eq j, show 4 * (j + 1) = 4 * j + 4 by ring, forwardLayersPts_add]
    rw [hlayers, hgrow_eq]
  have hfirst : law 0 (fun _ => 1) ≤ exp ((120 * d * K : ℝ) ^ 2 * log (4 / 3)) := by
    dsimp only [law]
    have hlen0 : forwardLayersPts V P_star d t₀ 0 = [] := rfl
    rw [hlen0, evalList, grow_toList_eq_sum]
    simp only [mul_one, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (2 : ℝ) ^ (reg 0).card * (2 / 3 : ℝ) ^ (reg 0).card = (4 / 3 : ℝ) ^ (reg 0).card := by
      rw [← mul_pow]; norm_num
    rw [hmul, show (4 / 3 : ℝ) ^ (reg 0).card = exp ((reg 0).card * log (4 / 3)) by
      rw [exp_nat_mul, exp_log (by norm_num)]]
    apply exp_le_exp.mpr
    have hcard : (reg 0).card ≤ (120 * d * K) ^ 2 :=
      (card_le_card (hreg_sub_V 0)).trans (card_image_le.trans hsize)
    have hcardR : ((reg 0).card : ℝ) ≤ ((120 * d * K : ℝ) ^ 2) := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcardR (log_nonneg (by norm_num))
  have hterminal : Z_star ≤ exp ((1060 * b * d : ℝ) * log (4 / 3)) * law g_fwd (fun _ => 1) := by
    have hfwd_in_V : ∀ e ∈ fwdHi, e.1 ∈ V_pts ∧ e.2 ∈ V_pts ∧ e.1 ≠ e.2 := fun e he => by
      rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
      have hle := layerEdgesPts_in_growRegion (s := d) (by have := List.mem_range.mp hk; omega) hek
      rcases mem_image.mp hle.1 with ⟨x1, hx1, hx1_eq⟩
      rcases mem_image.mp hle.2.1 with ⟨x2, hx2, hx2_eq⟩
      exact ⟨hx1_eq ▸ mem_image_of_mem _ (mem_filter.mp hx1).1,
             hx2_eq ▸ mem_image_of_mem _ (mem_filter.mp hx2).1, hle.2.2⟩
    have hdu := swap_duality_bound hU fwdHi hfwd_in_V
    apply hdu.trans
    have hlen_split : d - t₀ = 4 * g_fwd + (d - (t₀ + 4 * g_fwd)) := by
      dsimp only [t₀, g_fwd]; omega
    have hsplit : fwdHi =
        forwardLayersPts V P_star d t₀ (4 * g_fwd) ++
        forwardLayersPts V P_star d (t₀ + 4 * g_fwd) (d - (t₀ + 4 * g_fwd)) := by
      dsimp only [fwdHi]
      conv_lhs => rw [hlen_split]
      exact forwardLayersPts_add V P_star d t₀ (4 * g_fwd) (d - (t₀ + 4 * g_fwd))
    rw [hsplit, evalList_append]
    have hdrop : grow V_pts.toList (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd))
        (evalList (forwardLayersPts V P_star d (t₀ + 4 * g_fwd) (d - (t₀ + 4 * g_fwd))) (fun _ => 1))) ∅ ≤
        grow V_pts.toList (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => 1)) ∅ :=
      grow_mono _ (fun S => evalList_mono _ (fun T => evalList_le_one _ (fun _ => le_rfl) T) S) ∅
    apply hdrop.trans
    let remSites := (V_pts \ reg g_fwd).toList
    have hnd_app : ((reg g_fwd).toList ++ remSites).Nodup := by
      rw [List.nodup_append]
      refine ⟨(reg g_fwd).nodup_toList, (V_pts \ reg g_fwd).nodup_toList, fun x hx1 hx2 => ?_⟩
      exact (mem_sdiff.mp (Finset.mem_toList.mp hx2)).2 (Finset.mem_toList.mp hx1)
    have htoFin : ((reg g_fwd).toList ++ remSites).toFinset = V_pts := by
      rw [List.toFinset_append, toFinset_toList', toFinset_toList',
        Finset.union_sdiff_of_subset (hreg_sub_V g_fwd)]
    rw [grow_nodup_congr V_pts.nodup_toList hnd_app (by rw [toFinset_toList', htoFin]) _ ∅ (by simp),
      grow_append]
    -- Commute `grow remSites` inside `evalList (forwardLayersPts t₀ (4 * g_fwd))`:
    have hdisj_rem : ∀ x ∈ remSites, ∀ e ∈ forwardLayersPts V P_star d t₀ (4 * g_fwd),
        x ≠ e.1 ∧ x ≠ e.2 := by
      intro x hx e he
      have hx_not : x ∉ reg g_fwd := (mem_sdiff.mp (Finset.mem_toList.mp hx)).2
      rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
      have hke := layerEdgesPts_in_growRegion (s := t₀ + 4 * g_fwd) (by have := List.mem_range.mp hk; omega) hek
      exact ⟨fun h => hx_not (h ▸ hke.1), fun h => hx_not (h ▸ hke.2.1)⟩
    have hcomm_rem : grow remSites (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => 1)) =
        evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (grow remSites (fun _ => 1)) :=
      funext fun S => grow_comm_evalList hdisj_rem (fun _ => 1) S
    rw [hcomm_rem]
    -- Notice `grow remSites (fun _ => 1) S = (4 / 3) ^ remSites.length` identically!
    have hgrow_const : ∀ (xs : List Point) (S : Labels), grow xs (fun _ => 1) S = (4 / 3 : ℝ) ^ xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp [grow]
      | cons x xs ih => intro S; rw [grow, newSite, ih, ih, List.length_cons, pow_succ']; ring
    have hpull_eval : ∀ (es : List Edge) (c : ℝ) (S : Labels),
        evalList es (fun _ => c) S ≤ c * evalList es (fun _ => 1) S := by
      intro es c
      have heq : ∀ (es : List Edge) (S : Labels),
          evalList es (fun _ => c) S = c * evalList es (fun _ => 1) S := by
        intro es
        induction es with
        | nil => intro _; simp [evalList]
        | cons e es ih =>
          intro S; simp only [evalList, gateStep]
          split_ifs
          · exact ih S
          · rw [ih, ih]; ring
      exact fun S => le_of_eq (heq es S)
    have hpull_grow : ∀ (xs : List Point) (c : ℝ) (f : TestFn) (S : Labels),
        grow xs (fun T => c * f T) S = c * grow xs f S := by
      intro xs c f
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih => intro S; rw [grow, newSite, grow, newSite, ih, ih]; ring
    have h1 : grow (reg g_fwd).toList
        (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (grow remSites (fun _ => 1))) ∅ ≤
        (4 / 3 : ℝ) ^ remSites.length * law g_fwd (fun _ => 1) := by
      have hfg : grow remSites (fun _ => 1) = fun _ => (4 / 3 : ℝ) ^ remSites.length :=
        funext (hgrow_const remSites)
      rw [hfg]
      calc grow (reg g_fwd).toList
            (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => (4 / 3 : ℝ) ^ remSites.length)) ∅
          ≤ grow (reg g_fwd).toList (fun S => (4 / 3 : ℝ) ^ remSites.length *
              evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => 1) S) ∅ :=
            grow_mono _ (hpull_eval _ _) ∅
        _ = (4 / 3 : ℝ) ^ remSites.length * law g_fwd (fun _ => 1) := hpull_grow _ _ _ _
    apply h1.trans
    -- Bound `remSites.length = (V_pts \ reg g_fwd).card ≤ 960 * b * d ≤ 1060 * b * d`!
    have hrem_card : remSites.length ≤ 1060 * b * d := by
      dsimp only [remSites]
      rw [Finset.length_toList]
      have hsub_rem : V_pts \ reg g_fwd ⊆
          (V.filter fun x => (∀ p ∈ P_star, 0 ≤ gridDist x p) ∧
            (∃ p ∈ P_star, gridDist x p ≤ 4)).image siteToPoint := by
        intro q hq
        have ⟨hqV, hqnot⟩ := mem_sdiff.mp hq
        rcases mem_image.mp hqV with ⟨x, hxV, rfl⟩
        refine mem_image_of_mem _ (mem_filter.mpr ⟨hxV, fun _ _ => Nat.zero_le _, ?_⟩)
        exact Classical.byContradiction fun hno =>
          hqnot (mem_image_of_mem _ (mem_filter.mpr ⟨hxV, fun p hp =>
            Classical.byContradiction fun hle => by
              have hgap4 : d - (t₀ + 4 * g_fwd) ≤ 4 := by dsimp only [t₀, g_fwd]; omega
              exact hno ⟨p, hp, by omega⟩⟩))
      have hband := dist_band_card_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
        (by omega : 1 ≤ d) P_star Is hS_eq hI_side hI_lt (lo := 0) (hi := 4) (by omega : 4 ≤ d)
      have h1' : (V_pts \ reg g_fwd).card ≤ 5 * (Is.card * (48 * d)) :=
        ((card_le_card hsub_rem).trans card_image_le).trans hband
      have h2' : Is.card * (48 * d) ≤ (4 * b) * (48 * d) := Nat.mul_le_mul_right _ hIs_card
      nlinarith
    have hlaw_nn : 0 ≤ law g_fwd (fun _ => 1) := by
      obtain ⟨a, hp, ha⟩ := generated_rep (hgen g_fwd)
      rw [ha]; exact sum_nonneg fun S hS => mul_nonneg (hp S hS) (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hlaw_nn
    rw [show (4 / 3 : ℝ) ^ remSites.length = exp ((remSites.length : ℝ) * log (4 / 3)) by
      rw [exp_nat_mul, exp_log (by norm_num)]]
    apply exp_le_exp.mpr
    have hremR : (remSites.length : ℝ) ≤ (1060 * b * d : ℝ) := by exact_mod_cast hrem_card
    exact mul_le_mul_of_nonneg_right hremR (log_nonneg (by norm_num))
  -- Assemble `StrictSchedule Z_star`!
  have hB_nn : 0 ≤ forwardRoundB b d K := by
    unfold forwardRoundB
    have h43 : 0 ≤ log (4 / 3 : ℝ) := log_nonneg (by norm_num)
    positivity
  refine ⟨{
    α := forwardAlpha d
    B := forwardRoundB b d K
    t := forwardT d
    initial := (120 * d * K : ℝ) ^ 2 * log (4 / 3)
    extra := (1060 * b * d : ℝ) * log (4 / 3)
    groups := g_fwd
    V := reg
    law := law
    alpha_pos := halpha_pos
    alpha_le := halpha_le
    scale := hscale
    initial_nn := mul_nonneg (sq_nonneg _) (log_nonneg (by norm_num))
    overhead_nn := hB_nn
    first := hfirst
    rounds := fun j hj => by
      refine ⟨hgen j, ?_⟩
      have hs1 : 1 ≤ t₀ + 4 * j := by dsimp only [t₀]; omega
      have hs4 : t₀ + 4 * j + 4 ≤ d := by dsimp only [t₀, g_fwd] at hj ⊢; omega
      obtain ⟨r, hxs, hg, he_fn, hcost⟩ := concrete_forward_round (by omega : 2 ≤ d) hs1 hs4
        hx hy hxL hyL hsize P_star Is hIs_card hS_eq hI_side hI_lt
      have hreg_eq : reg (j + 1) = (growRegion V P_star d (t₀ + 4 * j + 4)).image siteToPoint := by
        dsimp only [reg]; rw [show t₀ + 4 * (j + 1) = t₀ + 4 * j + 4 by ring]
      have hxs' : r.xs = (reg (j + 1) \ reg j).toList := by
        rw [hreg_eq]; exact hxs
      exact ⟨r, hcost, hlaw_step j r hxs' hg he_fn⟩
    terminal := hterminal
  }, rfl, rfl, ?_⟩
  simp only [strictForwardCost,strictScheduleForward,forwardCostBound]
  have hg : ((d / 8 : ℕ) : ℝ) ≤ (g_fwd:ℝ) := by
    exact_mod_cast (by dsimp only [g_fwd,t₀]; omega : d / 8 ≤ g_fwd)
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr halpha_pos.le)))
      (mul_nonneg (sq_nonneg _) (log_nonneg (by norm_num)))) le_rfl)

end
end Paper.ReviewSlide
