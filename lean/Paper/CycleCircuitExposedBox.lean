import Paper.CycleCircuitExposedRate
import Paper.ShellJointRecordProjection

/-!
# Geometric boxes attached to stopping records
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


variable {ξ : Record}

theorem record_tests (hd : threshold ≤ d) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (hs : side v u) (hξ : ξ ∈ records N (K_of_d d) v u) :
    1 ≤ ξ.2.card ∧
    ξ.2.card ≤ 2 * (tiles N (K_of_d d) v u ξ.1 \ ξ.2).card ∧
    ((ξ.2 ∩ artificialCells (N*(K_of_d d))
      (tiles N (K_of_d d) v u ξ.1)).card:ℝ) / ξ.2.card ≤ tolerance (K_of_d d) := by
  obtain ⟨_,hj,_,ha,hf⟩ := mem_records.mp hξ
  have hK : 0 < K_of_d d := lt_of_lt_of_le (by decide) (cell_eight hd)
  have hk := occupied_pos hK hv hu ha ξ.1
  have hl := (occupied_le hK hv hu hs ha hj).trans
    (Nat.mul_le_mul_left 2 (empty_count hK hv hu ha ξ.1))
  have hr := hf.1.2
  unfold ratio chargeCells at hr
  rw [occ_record hξ] at hk hl hr
  exact ⟨hk,hl,hr⟩

variable (hd : threshold ≤ d) (hv : v ∈ grid (N_of_Ld L d)) (hu : u ∈ grid (N_of_Ld L d))
    (hs : side v u) (hξ : ξ ∈ records (N_of_Ld L d) (K_of_d d) v u)

def box (hd : threshold ≤ d) (hv : v ∈ grid (N_of_Ld L d)) (hu : u ∈ grid (N_of_Ld L d))
    (hs : side v u) (hξ : ξ ∈ records (N_of_Ld L d) (K_of_d d) v u) : Box L d :=
  let hK : 0 < K_of_d d := lt_of_lt_of_le (by decide) (cell_eight hd)
  let h₁ := (grid_mem.mp hv).1
  let h₂ := (grid_mem.mp hv).2
  let hRow := strip_bounds hK h₁ ξ.1 u.1
  let hCol := strip_bounds hK h₂ ξ.1 u.2
  let hj := (mem_records.mp hξ).2.1
  let ha := record_tests hd hv hu hs hξ
  { row := lo (K_of_d d) v.1 u.1 ξ.1
    lastRow := hi (N_of_Ld L d) (K_of_d d) v.1 u.1 ξ.1
    col := lo (K_of_d d) v.2 u.2 ξ.1
    lastCol := hi (N_of_Ld L d) (K_of_d d) v.2 u.2 ξ.1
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
    boundary := boundary_le hd ha.1 ha.2.2 }

theorem box_cost : boxCost (box hd hv hu hs hξ) ≤ exp (-(d:ℝ)/50000) := by
  have ht := record_tests hd hv hu hs hξ
  exact exp_le_exp.mpr (local_exponent hd ht.1 ht.2.2)

theorem box_cell (hN : 1 ≤ N_of_Ld L d) {x : Site L} (hx : x ∈ (box hd hv hu hs hξ).sites) :
    cellOf L d x ∈ tiles (N_of_Ld L d) (K_of_d d) v u ξ.1 := by
  unfold Box.sites at hx
  rw [physRect_eq_biUnion_cells (le_trans (by decide) (depth_large hd)) hN] at hx
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  rw [(show cellOf L d x = p from (mem_filter.mp hx).2)]
  exact hp

end
end Paper.CycleCircuit.Exposed
