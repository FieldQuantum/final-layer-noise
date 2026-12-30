import Paper.ReviewS8squareCyclicSpeed
import Paper.ReviewSlideAncestry

/-!
# The four-layer sweep visits the whole core
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {L d K : ℕ} (B : Box L d K)


open ReviewS8squareCyclic

private theorem axis_span (h : Regime L d K) {a b : ℕ} (hab : a ≤ b)
    (hb : b < count L d K * K) :
    let M := count L d K * K
    20*d ≤ (axisStart L M (b+1)-1)-axisStart L M a+1 := by
  intro M
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  have hw : 20*d ≤ L/M := (cell_width_bounds hd h.hK h.hN).1
  have hgap := axisStart_gap_ge (L := L) (M := M) (show a ≤ b+1 by omega)
  have hmul : 1*(L/M) ≤ (b+1-a)*(L/M) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hx,_⟩ := endpoints h hab hb
  omega

/-- The core used by the enlarged-cell argument is present at every time. -/
theorem activeCore_sub (h : Regime L d K) (s : ℕ) : B.activeCore ⊆ B.region s := by
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  let M := count L d K * K
  let x₀ := axisStart L M B.row
  let x₁ := axisStart L M (B.lastRow+1)-1
  let y₀ := axisStart L M B.col
  let y₁ := axisStart L M (B.lastCol+1)-1
  obtain ⟨hx,hxL⟩ := endpoints h B.hr B.hrM
  obtain ⟨hy,hyL⟩ := endpoints h B.hc B.hcM
  have hx' := axis_span h B.hr B.hrM
  have hy' := axis_span h B.hc B.hcM
  have hrect := innerRect_props hd hx' hy' hxL hyL
  have heq : B.activeCore = (innerRect L x₀ x₁ y₀ y₁ d).image siteToPoint :=
    (boxSites_image_eq hrect.2.2.1 hrect.2.2.2.1).symm
  have hv : B.sites = boxSites L x₀ x₁ y₀ y₁ := physRect_eq_boxSites hd h.hK h.hN
  rw [heq]
  intro p hp
  obtain ⟨x,hxI,rfl⟩ := mem_image.mp hp
  have hf := innerRect_farFrom_artSides hd (le_trans (Nat.le_succ _) hx)
    (le_trans (Nat.le_succ _) hy) hxL hyL hx' hy' hxI
  refine mem_image_of_mem _ (mem_filter.mpr ⟨hv.symm ▸ hrect.2.2.2.2.2.2 hxI,?_⟩)
  intro v hvw
  have hside : v ∈ artSides B.sites := (mem_filter.mp hvw).1
  rw [hv] at hside
  exact lt_of_le_of_lt (Nat.sub_le d s) (hf v hside)

theorem core_sweep {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ)
    (h : Regime L d K) {s : ℕ} {S : ℕ → Labels}
    (ht : Trace (reverseSlice σ B.sites B.wall d s 4) S) :
    let es := reverseSlice σ B.sites B.wall d s 4
    Sweep (gridNNEdges B.activeCore) es.length (listEdgeFn es) S := by
  intro es
  refine ⟨?_,gridNNEdges_degree_le_four _,?_⟩
  · intro p hp
    have hsub := B.activeCore_sub h s
    have hmem : p ∈ gridNNEdges (B.region s) := mem_filter.mpr
      ⟨mem_product.mpr ⟨hsub (gridNNEdges_mem_left hp),hsub (gridNNEdges_mem_right hp)⟩,
        (mem_filter.mp hp).2⟩
    have he : p ∈ es := List.mem_reverse.mpr (sweep_cover hσ hmem)
    obtain ⟨j,hj⟩ := List.get_of_mem he
    exact ⟨j.1,j.2,by rw [listEdgeFn,dif_pos j.2]; exact hj⟩
  · intro t ht' x hx
    have hm := ht.moves t ht' x hx
    exact ⟨mem_filter.mpr ⟨mem_range.mpr ht',hm.1⟩,hm.2⟩


end
end Paper.ReviewSlide.Box
