import Paper.ReviewWholeRate
import Paper.ReviewSlideLocal
import Paper.CycleCircuitExposedOne

/-! # SM S3, variable-width stopping boxes and their physical separation -/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.CycleCircuit.Exposed
open Paper.ReviewSlide (siteCell block block_in_grid siteCell_in_grid Box boxCost)
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}

theorem physical_gap (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ ReviewSlide.count L d K) (x y : Site L)
    (hgap : (siteCell L d K x).1 + 2 ≤ (siteCell L d K y).1 ∨
      (siteCell L d K y).1 + 2 ≤ (siteCell L d K x).1 ∨
      (siteCell L d K x).2 + 2 ≤ (siteCell L d K y).2 ∨
      (siteCell L d K y).2 + 2 ≤ (siteCell L d K x).2) :
    2*d < gridDist x y := by
  let M := ReviewSlide.count L d K * K
  have hM : 0 < M := Nat.mul_pos hN (hK)
  have hq : 20*d ≤ L/M := (ReviewSlide.cell_width_bounds hd hK hN).1
  have hq' : 0 < L/M := by omega
  have haxis (a b : Fin L) (h : axisIndex L M a + 2 ≤ axisIndex L M b) :
      2*d < natDist a b := by
    have he := (axis_gap_physical_dist hM hq' a.2 b.2 (le_refl 2) h).1
    unfold natDist
    omega
  rw [gridDist_eq_natDist]
  rcases hgap with h|h|h|h
  · exact (haxis x.1 y.1 h).trans_le (Nat.le_add_right _ _)
  · rw [natDist_comm x.1 y.1]
    exact (haxis y.1 x.1 h).trans_le (Nat.le_add_right _ _)
  · exact (haxis x.2 y.2 h).trans_le (Nat.le_add_left _ _)
  · rw [natDist_comm x.2 y.2]
    exact (haxis y.2 x.2 h).trans_le (Nat.le_add_left _ _)

variable {ξ : Record}

theorem record_tests (H : Width d K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (hs : side v u) (hξ : ξ ∈ records N (K) v u) :
    1 ≤ ξ.2.card ∧
    ξ.2.card ≤ 2 * (tiles N (K) v u ξ.1 \ ξ.2).card ∧
    ((ξ.2 ∩ artificialCells (N*(K))
      (tiles N (K) v u ξ.1)).card:ℝ) / ξ.2.card ≤ tolerance (K) := by
  obtain ⟨_,hj,_,ha,hf⟩ := mem_records.mp hξ
  have hK : 0 < K := lt_of_lt_of_le (by decide) (H.eight)
  have hk := occupied_pos hK hv hu ha ξ.1
  have hl := (occupied_le hK hv hu hs ha hj).trans
    (Nat.mul_le_mul_left 2 (empty_count hK hv hu ha ξ.1))
  have hr := hf.1.2
  unfold ratio chargeCells at hr
  rw [occ_record hξ] at hk hl hr
  exact ⟨hk,hl,hr⟩

variable (H : Width d K) (hv : v ∈ grid (ReviewSlide.count L d K)) (hu : u ∈ grid (ReviewSlide.count L d K))
    (hs : side v u) (hξ : ξ ∈ records (ReviewSlide.count L d K) (K) v u)

def box (H : Width d K) (hv : v ∈ grid (ReviewSlide.count L d K)) (hu : u ∈ grid (ReviewSlide.count L d K))
    (hs : side v u) (hξ : ξ ∈ records (ReviewSlide.count L d K) (K) v u) : Box L d K :=
  let hK : 0 < K := lt_of_lt_of_le (by decide) (H.eight)
  let h₁ := (grid_mem.mp hv).1
  let h₂ := (grid_mem.mp hv).2
  let hRow := strip_bounds hK h₁ ξ.1 u.1
  let hCol := strip_bounds hK h₂ ξ.1 u.2
  let hj := (mem_records.mp hξ).2.1
  let ha := record_tests H hv hu hs hξ
  { row := lo (K) v.1 u.1 ξ.1
    lastRow := hi (ReviewSlide.count L d K) (K) v.1 u.1 ξ.1
    col := lo (K) v.2 u.2 ξ.1
    lastCol := hi (ReviewSlide.count L d K) (K) v.2 u.2 ξ.1
    occupied := ξ.2
    hr := hRow.1
    hc := hCol.1
    hrM := hRow.2
    hcM := hCol.2
    hwidth := strip_width hK h₂ hs.1.2.2.1 hs.1.2.2.2 hj
    hheight := strip_width hK h₁ hs.1.1 hs.1.2.1 hj
    sub := (mem_records.mp hξ).2.2.1
    positive := ha.1
    empty := ha.2.1
    boundary := H.boundary_le ha.1 ha.2.2 }

theorem box_cost : boxCost (box H hv hu hs hξ) ≤ exp (-(d:ℝ)/46080) := by
  have ht := record_tests H hv hu hs hξ
  exact exp_le_exp.mpr (H.local_exponent ht.1 ht.2.2)

theorem box_cell (hN : 1 ≤ ReviewSlide.count L d K) {x : Site L} (hx : x ∈ (box H hv hu hs hξ).sites) :
    siteCell L d K x ∈ tiles (ReviewSlide.count L d K) (K) v u ξ.1 := by
  unfold Box.sites at hx
  rw [ReviewSlide.physRect_eq_biUnion_cells (le_trans (by decide) (depth_large H.deep)) H.positive hN] at hx
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  rw [(show siteCell L d K x = p from (mem_filter.mp hx).2)]
  exact hp

end
end Paper.ReviewWhole.Variable
