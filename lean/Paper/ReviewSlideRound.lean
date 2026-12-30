import Paper.ReviewSlideRect

/-!
# A four-layer growing round for variable block width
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

/-- **Concrete `StrictRound` on `V_s` with `strictRoundCost ≤ forwardRoundB b d K`** -/
theorem concrete_forward_round_data {L x0 x1 y0 y1 d b s K : ℕ} (hd : 2 ≤ d) (hs1 : 1 ≤ s) (hs4 : s + 4 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hsize : (boxSites L x0 x1 y0 y1).card ≤ (120 * d * K) ^ 2)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    let Vs := (growRegion V P_star d s).image siteToPoint
    let Vs4 := (growRegion V P_star d (s + 4)).image siteToPoint
    let roundEdges : List Edge :=
      ((List.finRange 4).flatMap fun r =>
        (matchingEdges L ⟨(s + r.1) % 4, Nat.mod_lt _ (by decide)⟩).filterMap fun e =>
          if inTerminalG V P_star d (s + r.1) e then
            some (siteToPoint e.1, siteToPoint e.2)
          else none)
    ∃ r : StrictRound Vs,
      r.xs = (Vs4 \ Vs).toList ∧
      r.g = roundEdges.length ∧
      (∀ t : Fin roundEdges.length, r.e t.1 = roundEdges.get t) ∧
      r.e = listEdgeFn roundEdges ∧ r.E = gridNNEdges Vs ∧
      r.xs.length ≤ 768*b*d ∧ r.roots.card ≤ 1+192*b*d ∧ r.E.card ≤ 2*V.card ∧
      strictRoundCost r (forwardAlpha d) (forwardT d) ≤ forwardRoundB b d K := by
  intro V Vs Vs4 roundEdges
  obtain ⟨roots, hroots_card, hspan⟩ := forward_roots_exist (by omega : 1 ≤ d) hs1 hx hy hxL hyL
    P_star Is hIs_card hS_eq hI_side hI_lt
  have hshell_card : (Vs4 \ Vs).card ≤ 768 * b * d := by
    have hsub : Vs4 \ Vs ⊆ (growRegion V P_star d (s + 4) \ growRegion V P_star d s).image siteToPoint := by
      intro p hp
      have ⟨hp4, hp0⟩ := mem_sdiff.mp hp
      rcases mem_image.mp hp4 with ⟨x, hx4, rfl⟩
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx4, fun hx0 => hp0 (mem_image_of_mem _ hx0)⟩)
    calc (Vs4 \ Vs).card ≤ ((growRegion V P_star d (s + 4) \ growRegion V P_star d s).image siteToPoint).card :=
          card_le_card hsub
      _ ≤ (growRegion V P_star d (s + 4) \ growRegion V P_star d s).card := card_image_le
      _ ≤ 768 * b * d := forward_shell_card_le (by omega) P_star Is hIs_card hS_eq hI_side hI_lt
  -- Note: `gridNNEdges Vs` has each undirected edge oriented in increasing coordinate order,
  -- whereas `matchingEdges` ALSO orients EVERY edge in increasing coordinate order!
  -- Let's verify: in `horizMatching`, `e.1.2 + 1 = e.2.2`; in `vertMatching`, `e.1.1 + 1 = e.2.1`!
  -- So EVERY edge in `gridNNEdges Vs` appears WITH THE EXACT SAME ORIENTATION in `roundEdges`!
  have hE_sub : ∀ p ∈ gridNNEdges Vs, p ∈ roundEdges := by
    intro p hp
    obtain ⟨r, e_phys, hm, hG, hor⟩ := four_layers_cover_V_s hs4 hp
    have hor_same : (siteToPoint e_phys.1, siteToPoint e_phys.2) = p := by
      rcases hor with heq | hrev
      · exact heq
      · -- Impossible! Both `e_phys ∈ matchingEdges` AND `p ∈ gridNNEdges` increase coordinate!
        exfalso
        have hp_inc := (mem_filter.mp hp).2
        have hme_inc : e_phys.1.1.1 + 1 = e_phys.2.1.1 ∧ e_phys.1.2.1 = e_phys.2.2.1 ∨
            e_phys.1.1.1 = e_phys.2.1.1 ∧ e_phys.1.2.1 + 1 = e_phys.2.2.1 := by
          unfold matchingEdges at hm
          split at hm
          · have h := mem_horizMatching.mp hm; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_horizMatching.mp hm; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_vertMatching.mp hm; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
          · have h := mem_vertMatching.mp hm; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
        have h1 : p.1 = siteToPoint e_phys.2 := congrArg Prod.fst hrev.symm
        have h2 : p.2 = siteToPoint e_phys.1 := congrArg Prod.snd hrev.symm
        rw [h1, h2] at hp_inc
        dsimp only [siteToPoint] at hp_inc
        rcases hp_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hme_inc with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
    simp only [roundEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    exact ⟨r, e_phys, hm, by rw [if_pos hG, hor_same]⟩
  -- Bound `(gridNNEdges Vs).card ≤ 2 * V.card ≤ 2 * (120 * d * K)^2`!
  have hE_area : (gridNNEdges Vs).card ≤ 2 * V.card := by
    suffices (gridNNEdges Vs).card ≤ 2 * Vs.card by
      exact this.trans (Nat.mul_le_mul_left 2 (card_image_le.trans (card_le_card (filter_subset _ _))))
    have hsum_deg : 2 * (gridNNEdges Vs).card ≤ ∑ x ∈ Vs, (incident (gridNNEdges Vs) x).card := by
      have h1 : ∀ p ∈ gridNNEdges Vs,
          (Vs.filter fun x => p ∈ incident (gridNNEdges Vs) x).card = 2 := by
        intro p hp
        have hpair : Vs.filter (fun x => p ∈ incident (gridNNEdges Vs) x) = {p.1, p.2} := by
          ext x; simp only [mem_filter, incident, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, _, h | h⟩; exact Or.inl h.symm; exact Or.inr h.symm
          · rintro (rfl | rfl)
            · exact ⟨gridNNEdges_mem_left hp, hp, Or.inl rfl⟩
            · exact ⟨gridNNEdges_mem_right hp, hp, Or.inr rfl⟩
        rw [hpair, card_pair (gridNNEdges_proper hp)]
      have hdouble : (∑ p ∈ gridNNEdges Vs, (Vs.filter fun x => p ∈ incident (gridNNEdges Vs) x).card) =
          ∑ x ∈ Vs, (incident (gridNNEdges Vs) x).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro x _
        rw [← Finset.sum_filter]
        have hf : (gridNNEdges Vs).filter (fun p => p ∈ incident (gridNNEdges Vs) x) =
            incident (gridNNEdges Vs) x := by
          ext p; simp [incident]
        rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← hdouble, sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
    have hdeg_sum : ∑ x ∈ Vs, (incident (gridNNEdges Vs) x).card ≤ 4 * Vs.card := by
      calc _ ≤ ∑ _x ∈ Vs, 4 := sum_le_sum fun x _ => gridNNEdges_degree_le_four Vs x
        _ = 4 * Vs.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hE_card : (gridNNEdges Vs).card ≤ 2 * (120 * d * K) ^ 2 :=
    hE_area.trans (Nat.mul_le_mul_left 2 hsize)
  let eFun : ℕ → Edge := fun t =>
    if h : t < roundEdges.length then roundEdges.get ⟨t, h⟩ else ((0, 0), (0, 0))
  let R : StrictRound Vs := {
    xs := (Vs4 \ Vs).toList
    E := gridNNEdges Vs
    roots := roots
    g := roundEdges.length
    e := eFun
    span := hspan
    fresh := fun p hp => by
      have h1 := gridNNEdges_mem_left hp
      have h2 := gridNNEdges_mem_right hp
      simp only [Finset.mem_toList, mem_sdiff]
      exact ⟨fun h => h.2 h1, fun h => h.2 h2⟩
    cover := fun p hp => by
      obtain ⟨idx, hidx⟩ := List.get_of_mem (hE_sub p hp)
      exact ⟨idx.1, idx.2, by dsimp only [eFun]; rw [dif_pos idx.2]; exact hidx⟩
    degree := gridNNEdges_degree_le_four Vs
  }
  refine ⟨R, rfl, rfl, fun t => by dsimp only [R, eFun]; rw [dif_pos t.2], rfl, rfl,
    by simpa only [R,Finset.length_toList] using hshell_card,hroots_card,hE_area,?_⟩
  unfold strictRoundCost forwardRoundB
  dsimp only [R]
  rw [Finset.length_toList]
  have hlog43 : (0 : ℝ) < log (4 / 3) := log_pos (by norm_num)
  have hlogd : (0 : ℝ) < log (d : ℝ) := log_pos (by exact_mod_cast (show 1 < d by omega))
  have h54 : (0 : ℝ) < log (5 / 4) := log_pos (by norm_num)
  have halpha : 0 < forwardAlpha d := by unfold forwardAlpha; positivity
  have hxsR : ((Vs4 \ Vs).card : ℝ) ≤ (768 * b * d : ℝ) := by exact_mod_cast hshell_card
  have hrootsR : (roots.card : ℝ) ≤ (1 + 192 * b * d : ℝ) := by exact_mod_cast hroots_card
  have hER : ((gridNNEdges Vs).card : ℝ) ≤ 2 * ((120 * d * K : ℝ) ^ 2) := by
    exact_mod_cast hE_card
  have hterm1 : ((Vs4 \ Vs).card : ℝ) * log (4 / 3) ≤ (768 * b * d : ℝ) * log (4 / 3) :=
    mul_le_mul_of_nonneg_right hxsR hlog43.le
  have hterm2 :
      forwardAlpha d * ((roots.card : ℝ) + ((gridNNEdges Vs).card : ℝ) * exp (-(forwardT d))) ≤
      forwardAlpha d * ((1 + 192 * b * d : ℝ) + 2 * ((120 * d * K : ℝ) ^ 2) * exp (-(forwardT d))) := by
    apply mul_le_mul_of_nonneg_left _ halpha.le
    exact add_le_add hrootsR (mul_le_mul_of_nonneg_right hER (exp_pos _).le)
  linarith

theorem concrete_forward_round {L x0 x1 y0 y1 d b s K : ℕ} (hd : 2 ≤ d) (hs1 : 1 ≤ s) (hs4 : s + 4 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hsize : (boxSites L x0 x1 y0 y1).card ≤ (120 * d * K) ^ 2)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    let Vs := (growRegion V P_star d s).image siteToPoint
    let Vs4 := (growRegion V P_star d (s + 4)).image siteToPoint
    let roundEdges : List Edge :=
      ((List.finRange 4).flatMap fun r =>
        (matchingEdges L ⟨(s + r.1) % 4, Nat.mod_lt _ (by decide)⟩).filterMap fun e =>
          if inTerminalG V P_star d (s + r.1) e then
            some (siteToPoint e.1, siteToPoint e.2)
          else none)
    ∃ r : StrictRound Vs,
      r.xs = (Vs4 \ Vs).toList ∧
      r.g = roundEdges.length ∧
      (∀ t : Fin roundEdges.length, r.e t.1 = roundEdges.get t) ∧
      strictRoundCost r (forwardAlpha d) (forwardT d) ≤ forwardRoundB b d K := by

  obtain ⟨r,hr,hg,he,_,_,_,_,_,hb⟩ :=
    concrete_forward_round_data hd hs1 hs4 hx hy hxL hyL hsize P_star Is
      hIs_card hS_eq hI_side hI_lt
  exact ⟨r,hr,hg,he,hb⟩

end
end Paper.ReviewSlide
