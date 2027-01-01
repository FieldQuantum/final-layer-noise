import Paper.ReviewS8squareCyclicLayers
import Paper.ShellCutCircuit

/-!
# Reversed gate order on each rectangle and its exact light-cone speed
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


theorem heisEdgeList_filter_eq (σ : ℕ → Fin 4) {L d r : ℕ}
    (V_rect A_star : Fin r → Finset (Site L))
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V_rect i) (V_rect j))
    (i : Fin r) :
    let G_all : Finset (Fin (edges σ L d).length) :=
      univ.filter fun k => ∃ j : Fin r,
        inTerminalG (V_rect j) (Pstar (V_rect j) (A_star j) d) d
          (ShellCut.layerOf σ L d k) ((edges σ L d).get k)
    let gList_all : List (Fin (edges σ L d).length) :=
      (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
    let t := gList_all.length
    ((List.range t).filterMap fun j =>
      if h : j < t then
        let e := (edges σ L d).get (gList_all.get ⟨t - 1 - j, by omega⟩)
        if e.1 ∈ V_rect i then some (siteToPoint e.1, siteToPoint e.2) else none
      else none) =
    (forwardLayersPts σ (V_rect i) (Pstar (V_rect i) (A_star i) d) d 0 d).reverse := by
  intro G_all gList_all t

  let f : Fin (edges σ L d).length → Option Edge := fun k =>
    let e := (edges σ L d).get k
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

  let g : ℕ × (Site L × Site L) → Option Edge := fun ⟨ℓ, e⟩ =>
    if inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d ℓ e then
      some (siteToPoint e.1, siteToPoint e.2)
    else none
  have hcle : ShellCut.timedEdges σ L d = (List.finRange (edges σ L d).length).map fun k =>
      (ShellCut.layerOf σ L d k, (edges σ L d).get k) := by
    refine List.ext_getElem (by simp [ShellCut.timedEdges_length]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    have h := ShellCut.timedEdges_get_eq σ L d ⟨j, by simpa using hj2⟩
    simpa [List.get_eq_getElem] using h
  have hfg : gList_all.filterMap f = (ShellCut.timedEdges σ L d).filterMap g := by
    rw [hcle, List.filterMap_map]
    dsimp only [gList_all]
    rw [List.filterMap_filter]
    refine congrArg (fun fn => (List.finRange (edges σ L d).length).filterMap fn) ?_
    funext k
    simp only [Function.comp_apply, f, g]
    by_cases hG : inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
        (ShellCut.layerOf σ L d k) ((edges σ L d).get k)
    · have hkG : k ∈ G_all := mem_filter.mpr ⟨mem_univ k, i, hG⟩
      simp only [List.get_eq_getElem] at hG ⊢
      simp [hkG, hG, hG.1]
    · by_cases hkG : k ∈ G_all
      · rcases (mem_filter.mp hkG).2 with ⟨j, hGj⟩
        have hnot : ((edges σ L d).get k).1 ∉ V_rect i := fun hin => by
          have hij : i = j := Classical.byContradiction fun hne =>
            Finset.disjoint_left.mp (hdisj i j hne) hin hGj.1
          exact hG (hij ▸ hGj)
        simp only [List.get_eq_getElem] at hG hnot ⊢
        simp [hkG, hG, hnot]
      · simp only [List.get_eq_getElem] at hG ⊢
        simp [hkG, hG]
  rw [hfg]
  unfold ShellCut.timedEdges forwardLayersPts layerEdgesPts
  rw [List.filterMap_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun ℓ _ => ?_)
  rw [List.filterMap_map]
  simp only [Function.comp_def, g, Nat.zero_add]

theorem heisCone_dist_le_d (σ : ℕ → Fin 4) {L d : ℕ} {V_all : Type} [DecidableEq V_all]
    (G_all : Finset (Fin (edges σ L d).length))
    (φ : V_all → Point)
    (e : ℕ → V_all × V_all)
    (gList_all : List (Fin (edges σ L d).length))
    (hgList : gList_all = (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all)
    (he_pt : ∀ j (hj : j < gList_all.length),
      φ (e j).1 = siteToPoint ((edges σ L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).1 ∧
      φ (e j).2 = siteToPoint ((edges σ L d).get (gList_all.get ⟨gList_all.length - 1 - j, by omega⟩)).2)
    (he_disj_pt : ∀ j₁ j₂ (hj1 : j₁ < gList_all.length) (hj2 : j₂ < gList_all.length),
      j₁ ≠ j₂ →
      ShellCut.layerOf σ L d (gList_all.get ⟨gList_all.length - 1 - j₁, by omega⟩) =
      ShellCut.layerOf σ L d (gList_all.get ⟨gList_all.length - 1 - j₂, by omega⟩) →
      (e j₁).1 ≠ (e j₂).1 ∧ (e j₁).1 ≠ (e j₂).2 ∧ (e j₁).2 ≠ (e j₂).1 ∧ (e j₁).2 ≠ (e j₂).2)
    (A : Set V_all) (y : V_all)
    (hy : y ∈ cone (fun j => {e j}) A gList_all.length) :
    ∃ x ∈ A, ptDist (φ x) (φ y) ≤ d := by
  let t := gList_all.length

  have hg_mono : ∀ (a b : Fin t), a ≤ b →
      ShellCut.layerOf σ L d (gList_all.get a) ≤ ShellCut.layerOf σ L d (gList_all.get b) := by
    intro a b hab
    have hpw : gList_all.Pairwise (· < ·) := by
      rw [hgList]
      exact List.Pairwise.filter _ (by
        rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ShellCut.layerOf_mono (le_of_lt (List.pairwise_iff_getElem.mp hpw a.1 b.1 a.2 b.2 hlt))

  let layerEnd (s : ℕ) : ℕ := (univ.filter fun m : Fin t => d - s ≤ ShellCut.layerOf σ L d (gList_all.get m)).card
  have hlayer_zero : layerEnd 0 = 0 := by
    dsimp only [layerEnd]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _
    have hlt := (ShellCut.layerOf_spec σ L d (gList_all.get m)).1
    omega
  have hlayer_d : layerEnd d = t := by
    dsimp only [layerEnd]
    have hfilt : (univ.filter fun m : Fin t => d - d ≤ ShellCut.layerOf σ L d (gList_all.get m)) = univ := by
      ext m; simp
    rw [hfilt, card_univ, Fintype.card_fin]
  have hlayer_le_t : ∀ s, layerEnd s ≤ t := fun s =>
    (card_le_univ _).trans_eq (Fintype.card_fin t)
  have hlayer_mono : ∀ s, layerEnd s ≤ layerEnd (s + 1) := fun s =>
    card_le_card fun m hm => mem_filter.mpr ⟨mem_univ m, le_trans (by omega) (mem_filter.mp hm).2⟩

  have hlayer_iff : ∀ s (m : Fin t),
      d - s ≤ ShellCut.layerOf σ L d (gList_all.get m) ↔ t - layerEnd s ≤ m.1 := by
    intro s m
    let S : Finset (Fin t) := univ.filter fun q => d - s ≤ ShellCut.layerOf σ L d (gList_all.get q)
    have hup : ∀ q₁ q₂ : Fin t, q₁ ∈ S → q₁ ≤ q₂ → q₂ ∈ S := fun q₁ q₂ h1 hle =>
      mem_filter.mpr ⟨mem_univ q₂, le_trans (mem_filter.mp h1).2 (hg_mono q₁ q₂ hle)⟩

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
          ShellCut.layerOf σ L d (gList_all.get ⟨t - 1 - (layerEnd s + k), by
            have hlt1 := hlayer_le_t (s + 1); have hmo := hlayer_mono s; dsimp only [t] at hlt1 ⊢; omega⟩) =
          d - 1 - s := fun k hk => by
        have hlt_t : layerEnd s + k < t := by
          have := hlayer_le_t (s + 1); have := hlayer_mono s; omega
        let m : Fin t := ⟨t - 1 - (layerEnd s + k), by omega⟩
        have h1 : d - (s + 1) ≤ ShellCut.layerOf σ L d (gList_all.get m) :=
          (hlayer_iff (s + 1) m).mpr (by dsimp only [m]; omega)
        have h2 : ¬ (d - s ≤ ShellCut.layerOf σ L d (gList_all.get m)) := fun h => by
          have := (hlayer_iff s m).mp h; dsimp only [m] at this; omega
        dsimp only [m] at h1 h2; omega
      obtain ⟨w, hw, hdw⟩ := cone_matching_dist_one e (layerEnd s) (layerEnd (s + 1) - layerEnd s)
        (fun x z => ptDist (φ x) (φ z))
        (fun x => by unfold ptDist natDist; simp)
        (fun k hk => by
          have hj : layerEnd s + k < t := by have := hlayer_le_t (s + 1); have := hlayer_mono s; omega
          have ⟨h1, h2⟩ := he_pt (layerEnd s + k) hj
          have hd1 : gridDist ((edges σ L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).1
              ((edges σ L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).2 = 1 :=
            (edges_proper (σ := σ) (d := d) (List.get_mem _ _)).2
          have hpd : ptDist (siteToPoint ((edges σ L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).1)
              (siteToPoint ((edges σ L d).get (gList_all.get ⟨t - 1 - (layerEnd s + k), by omega⟩)).2) = 1 := by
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


end
end Paper.ReviewS8squareCyclic
