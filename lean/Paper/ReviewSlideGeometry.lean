import Paper.ReviewSlideForward
import Paper.ReviewSlideBackward
import Paper.ReviewSlideCoverage
import Paper.ReviewSlideSharp

/-!
# Cell rectangles at all widths with nine times the squared width at most the depth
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

variable {L d K r : ℕ}

structure Regime (L d K : ℕ) : Prop where
  hd : 16 ≤ d
  hK : 1 ≤ K
  small : 9*K^2 ≤ d
  half : 2 * forwardAlpha d ≤ 1
  hN : 1 ≤ count L d K
  pos : 0 < forwardAlpha d
  upper : forwardAlpha d ≤ 1
  scale : forwardAlpha d * forwardT d = log (5 / 4) / 8

structure Box (L d K : ℕ) where
  row : ℕ
  lastRow : ℕ
  col : ℕ
  lastCol : ℕ
  occupied : Labels
  hr : row ≤ lastRow
  hc : col ≤ lastCol
  hrM : lastRow < count L d K * K
  hcM : lastCol < count L d K * K
  hwidth : lastCol - col + 1 ≤ 3 * K
  hheight : lastRow - row + 1 ≤ 3 * K
  sub : occupied ⊆ Icc row lastRow ×ˢ Icc col lastCol
  positive : 1 ≤ occupied.card
  empty : occupied.card ≤ 2 * ((Icc row lastRow ×ˢ Icc col lastCol) \ occupied).card
  boundary : 2 * (occupied ∩ artificialCells (count L d K * K)
    (Icc row lastRow ×ˢ Icc col lastCol)).card ≤ occupied.card

namespace Box

variable (B : Box L d K)

def cells : Labels := Icc B.row B.lastRow ×ˢ Icc B.col B.lastCol

def k := B.occupied.card

def art := artificialCells (count L d K * K) B.cells

def b := (B.occupied ∩ B.art).card

def sites := physRect L d K B.row B.lastRow B.col B.lastCol

def allowed := B.occupied.biUnion (cellSites L d K)

def wall := Pstar B.sites B.allowed d

def points := B.sites.image siteToPoint

def sequence := (forwardLayersPts B.sites B.wall d 0 d).reverse

def high := (forwardLayersPts B.sites B.wall d (d/2) (d-d/2)).reverse

def low := (forwardLayersPts B.sites B.wall d 0 (d/2)).reverse

def reaches (S : Labels) : Prop :=
  ∀ u ∈ B.occupied \ B.art, ∃ x ∈ cellSites L d K u, ∃ y ∈ S, ptDist (siteToPoint x) y ≤ d

instance instDecReaches (S : Labels) : Decidable (B.reaches S) := by
  unfold reaches
  infer_instance

def midpoint (U : Labels) := ∑ H ∈ B.points.powerset,
  flowList B.points B.high (seedPts B.points U) H

def restricted (U : Labels) := ∑ H ∈ B.points.powerset.filter B.reaches,
  flowList B.points B.sequence (seedPts B.points U) H

def idleSites : Finset (Site L) :=
  B.sites.filter fun x => ∀ t < d, ∀ e ∈ matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩,
    inTerminalG B.sites B.wall d t e → x ≠ e.1 ∧ x ≠ e.2

theorem idle_mem {x : Site L} : x ∈ B.idleSites ↔ x ∈ B.sites ∧
    ∀ t < d, ∀ e ∈ matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩,
      inTerminalG B.sites B.wall d t e → x ≠ e.1 ∧ x ≠ e.2 :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

theorem allowed_sub (h : Regime L d K) : B.allowed ⊆ B.sites := by
  unfold sites
  rw [physRect_eq_biUnion_cells (le_trans (by decide) h.hd) h.hK h.hN]
  exact biUnion_subset_biUnion_of_subset_left _ B.sub

theorem cells_size : B.cells.card ≤ 9 * (K)^2 := by
  have hr := B.hr
  have hc := B.hc
  unfold cells
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  refine (Nat.mul_le_mul (show B.lastRow + 1 - B.row ≤ 3 * K from
    by have := B.hheight; omega) (show B.lastCol + 1 - B.col ≤ 3 * K from
    by have := B.hwidth; omega)).trans_eq ?_
  ring

theorem k_le (h : Regime L d K) : B.k ≤ d :=
  (card_le_card B.sub).trans (B.cells_size.trans h.small)

theorem sites_size (h : Regime L d K) : B.sites.card ≤ (120 * d * K)^2 :=
  physRect_card_le_120 (le_trans (by decide) h.hd) h.hK h.hN B.hr B.hc B.hrM B.hcM
    B.hheight B.hwidth

theorem sequence_split : B.sequence = B.high ++ B.low := by
  unfold sequence high low
  rw [← List.reverse_append]
  congr 1
  have h := forwardLayersPts_add B.sites B.wall d 0 (d/2) (d-d/2)
  rw [show d/2 + (d-d/2) = d by omega, Nat.zero_add] at h
  exact h

theorem input_paths (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    ∃ p : MarkedHistories (B.midpoint U) (B.restricted U),
      p.d = d ∧ p.k = B.k ∧ p.n = d / 8 := by
  unfold restricted
  rw [B.sequence_split]
  exact concrete_backward_paths h.hd h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub (B.k_le h)
    B.boundary B.empty U hu

theorem endpoints (h : Regime L d K) {a c : ℕ} (ha : a ≤ c)
    (hc : c < count L d K * K) :
    let M := count L d K * K
    axisStart L M a + 1 ≤ axisStart L M (c+1) - 1 ∧ axisStart L M (c+1) - 1 < L := by
  intro M
  have hd := h.hd
  have hd₁ : 1 ≤ d := by omega
  have hm : 0 < M := Nat.mul_pos h.hN h.hK
  have hw : 20 * d ≤ L / M := (cell_width_bounds hd₁ h.hK h.hN).1
  have hg := axisStart_gap_ge (L := L) (M := M) (show a ≤ c+1 by omega)
  have hx : 1 * (L/M) ≤ (c+1-a) * (L/M) := Nat.mul_le_mul_right _ (by omega)
  have hy := (axisStart_mono (L := L) (M := M) (show c+1 ≤ M from hc)).trans_eq
    (axisStart_end hm)
  omega

theorem idle_le (h : Regime L d K) : B.idleSites.card ≤ idleBound B.b d := by
  have hd := h.hd
  obtain ⟨hx,hxL⟩ := endpoints h B.hr B.hrM
  obtain ⟨hy,hyL⟩ := endpoints h B.hc B.hcM
  obtain ⟨Is,hc,he,hs,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  unfold idleSites sites
  rw [physRect_eq_boxSites (by omega) h.hK h.hN]
  exact idle_wires_card_le (by omega) hx hy hxL hyL B.wall Is hc he hs hl


theorem midpoint_schedule (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    ∃ q : StrictSchedule (B.midpoint U),
      q.α = forwardAlpha d ∧ q.groups = (d - d/2)/4 ∧
      strictForwardCost (strictScheduleForward q) ≤ forwardCostBound B.b d K := by
  have hd := h.hd
  obtain ⟨hx,hxL⟩ := endpoints h B.hr B.hrM
  obtain ⟨hy,hyL⟩ := endpoints h B.hc B.hcM
  obtain ⟨Is,hc,he,hs,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  have hsize := B.sites_size h
  have hus := hu.trans (image_subset_image (B.allowed_sub h))
  unfold midpoint points high
  unfold sites at hsize hus ⊢
  rw [physRect_eq_boxSites (by omega) h.hK h.hN] at hsize hus ⊢
  exact concrete_forward_schedule h.hd (le_trans (Nat.le_succ _) hx) (le_trans (Nat.le_succ _) hy)
    hxL hyL hsize h.pos h.upper h.scale B.wall Is hc he hs hl U hus

theorem restricted_le (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.restricted U ≤ exp (forwardCostBound B.b d K - penalty (d/8) B.k) := by
  obtain ⟨sched,ha,_,hs⟩ := B.midpoint_schedule h U hu
  obtain ⟨paths,_,hk,hn⟩ := B.input_paths h U hu
  have hc := collision sched (by rw [ha]; exact h.half)
  rw [←hk,←hn,sub_eq_add_neg,exp_add]
  refine paths.branch.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (paths.norm.trans (hc.trans (exp_le_exp.mpr hs))) (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (history_decay paths.size paths.n (paths.path a)) (paths.pos a)

end Box

end
end Paper.ReviewSlide
