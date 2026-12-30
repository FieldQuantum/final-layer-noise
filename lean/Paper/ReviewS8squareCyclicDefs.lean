import Paper.ReviewS8squareCyclicLayers
import Paper.ReviewSlideGeometry
import Paper.ShellCutCircuit

/-!
# Scheduled terminal gates, touched sites and idle-wire bounds
-/

set_option autoImplicit false
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

theorem non_artificial_cell_touched {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) {L d K r0 r1 c0 c1 : ℕ}
    (hd : 4 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < count L d K * K) (hcM : c1 < count L d K * K)
    (A_star : Finset (Site L)) {u : Point}
    (huV : u ∈ Icc r0 r1 ×ˢ Icc c0 c1)
    (hu_nonart : u ∉ artificialCells (count L d K * K) (Icc r0 r1 ×ˢ Icc c0 c1))
    {x : Site L} (hx : x ∈ cellSites L d K u) :
    ∃ k : Fin (edges σ L d).length,
      inTerminalG (physRect L d K r0 r1 c0 c1)
        (Pstar (physRect L d K r0 r1 c0 c1) A_star d) d (ShellCut.layerOf σ L d k) ((edges σ L d).get k) ∧
      (((edges σ L d).get k).1 = x ∨ ((edges σ L d).get k).2 = x) := by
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
    ReviewSlide.non_artificial_cell_far_from_artSides hd hK hN hr hc hrM hcM huV hu_nonart hx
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
  obtain ⟨r, hr_m⟩ := internal_edge hσ (d - 4) hxy
  let t : ℕ := (d - 4) + r.1
  have ht_lt : t < d := by dsimp only [t]; omega
  have hfar3_y : farFrom P_star 3 y := farFrom_step hfar4 (by omega)
  have hdt : d - (t + 1) ≤ 3 := by dsimp only [t]; omega
  have hmem_layer : ∀ e : Site L × Site L,
      e ∈ matchingEdges L (σ t) →
      ∃ k : Fin (edges σ L d).length, ShellCut.layerOf σ L d k = t ∧ (edges σ L d).get k = e := by
    intro e he
    have hmem : (t, e) ∈ ShellCut.timedEdges σ L d := by
      unfold ShellCut.timedEdges
      exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht_lt, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨idx, hidx⟩ := List.get_of_mem hmem
    let k : Fin (edges σ L d).length := ⟨idx.1, (ShellCut.timedEdges_length σ L d) ▸ idx.2⟩
    have hget := ShellCut.timedEdges_get_eq σ L d k
    have hidx_eq : (⟨k.1, (ShellCut.timedEdges_length σ L d).symm ▸ k.2⟩ : Fin (ShellCut.timedEdges σ L d).length) = idx :=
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

theorem idle_wires_card_le {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) {L x0 x1 y0 y1 d b : ℕ}
    (hd : 4 ≤ d) (hx : x0 + 1 ≤ x1) (_hy : y0 + 1 ≤ y1) (hxL : x1 < L) (_hyL : y1 < L)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    let J := V.filter fun x => ∀ t < d, ∀ e ∈ matchingEdges L (σ t),
      inTerminalG V P_star d t e → x ≠ e.1 ∧ x ≠ e.2
    J.card ≤ idleBound b d := by
  intro V J
  -- Every `x ∈ V` with `farFrom P_star 4 x` has a neighbor `y ∈ V` (`gridDist x y = 1`),
  -- covered in the last 4 layers `d - 4 .. d - 1`!
  have hJ_sub : J ⊆ V.filter fun x => (∀ p ∈ P_star, 0 ≤ gridDist x p) ∧ (∃ p ∈ P_star, gridDist x p ≤ 4) := by
    intro x hxJ
    simp only [J, mem_filter] at hxJ
    obtain ⟨hxV, hnt⟩ := hxJ
    refine mem_filter.mpr ⟨hxV, fun _ _ => Nat.zero_le _, ?_⟩
    exact Classical.byContradiction fun hno => by
      have hfar4 : farFrom P_star 4 x := fun p hp =>
        Classical.byContradiction fun hle => hno ⟨p, hp, by omega⟩
      -- Pick an internal neighbor `y ∈ V` of `x` (exists since `x0 + 1 ≤ x1`)!
      have hxV' := (mem_filter.mp hxV).2
      have hex_y : ∃ y ∈ V, gridDist x y = 1 := by
        by_cases hxr : x.1.1 < x1
        · refine ⟨(⟨x.1.1 + 1, by omega⟩, x.2), mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
          rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
        · refine ⟨(⟨x.1.1 - 1, by omega⟩, x.2), mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
          rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
      obtain ⟨y, hyV, hxy⟩ := hex_y
      obtain ⟨r, hr⟩ := internal_edge hσ (d - 4) hxy
      let t := (d - 4) + r.1
      have ht_lt : t < d := by dsimp only [t]; omega
      have hfar3_y : farFrom P_star 3 y := farFrom_step hfar4 (by omega)
      have hdt : d - (t + 1) ≤ 3 := by dsimp only [t]; omega
      rcases hr with he | he
      · have hG : inTerminalG V P_star d t (x, y) :=
          ⟨hxV, hyV, farFrom_mono hfar4 (by omega), farFrom_mono hfar3_y hdt⟩
        exact (hnt t ht_lt (x, y) he hG).1 rfl
      · have hG : inTerminalG V P_star d t (y, x) :=
          ⟨hyV, hxV, farFrom_mono hfar3_y hdt, farFrom_mono hfar4 (by omega)⟩
        exact (hnt t ht_lt (y, x) he hG).2 rfl
  have hband := dist_band_card_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
    (by omega : 1 ≤ d) P_star Is hS_eq hI_side hI_lt (lo := 0) (hi := 4) hd
  have h1 : J.card ≤ 5 * (Is.card * (48 * d)) := (card_le_card hJ_sub).trans hband
  have h2 : Is.card * (48 * d) ≤ (4 * b) * (48 * d) := Nat.mul_le_mul_right _ hIs_card
  unfold idleBound
  nlinarith



end
end Paper.ReviewS8squareCyclic

namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section


variable {L d K : ℕ} (B : Box L d K)

def scheduledSequence (σ : ℕ → Fin 4) := (ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d 0 d).reverse

def scheduledHigh (σ : ℕ → Fin 4) := (ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d (d/2) (d-d/2)).reverse

def scheduledLow (σ : ℕ → Fin 4) := (ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d 0 (d/2)).reverse

def scheduledMidpoint (σ : ℕ → Fin 4) (U : Labels) := ∑ H ∈ B.points.powerset,
  flowList B.points (B.scheduledHigh σ) (seedPts B.points U) H

def scheduledRestricted (σ : ℕ → Fin 4) (U : Labels) := ∑ H ∈ B.points.powerset.filter B.reaches,
  flowList B.points (B.scheduledSequence σ) (seedPts B.points U) H

def scheduledIdle (σ : ℕ → Fin 4) : Finset (Site L) :=
  B.sites.filter fun x => ∀ t < d, ∀ e ∈ matchingEdges L (σ t),
    inTerminalG B.sites B.wall d t e → x ≠ e.1 ∧ x ≠ e.2

theorem scheduledIdle_mem (σ : ℕ → Fin 4) {x : Site L} : x ∈ B.scheduledIdle σ ↔ x ∈ B.sites ∧
    ∀ t < d, ∀ e ∈ matchingEdges L (σ t),
      inTerminalG B.sites B.wall d t e → x ≠ e.1 ∧ x ≠ e.2 :=
  by unfold scheduledIdle; rw [Finset.mem_filter]

theorem scheduledIdle_le {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) : (B.scheduledIdle σ).card ≤ idleBound B.b d := by
  have hd := h.hd
  obtain ⟨hx,hxL⟩ := endpoints h B.hr B.hrM
  obtain ⟨hy,hyL⟩ := endpoints h B.hc B.hcM
  obtain ⟨Is,hc,he,hs,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  unfold scheduledIdle sites
  rw [physRect_eq_boxSites (by omega) h.hK h.hN]
  exact ReviewS8squareCyclic.idle_wires_card_le hσ (by omega) hx hy hxL hyL B.wall Is hc he hs hl




end
end Paper.ReviewSlide.Box
