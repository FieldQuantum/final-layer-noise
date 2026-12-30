import Paper.ReviewS8squareCyclicDefs
import Paper.ReviewSlideIterate

/-!
# Every growing slice has a complete sweep with the same cost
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


/-- No canonical ordering is needed for the sweep on the previous slice. -/
theorem sweep_cover {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ)
    {L d s : ℕ} {V P : Finset (Site L)} {p : Edge}
    (hp : p ∈ gridNNEdges ((growRegion V P d s).image siteToPoint)) :
    p ∈ forwardLayersPts σ V P d s 4 := by
  have he1 := gridNNEdges_mem_left hp
  have he2 := gridNNEdges_mem_right hp
  rcases mem_image.mp he1 with ⟨x, hxI, hx_eq⟩
  rcases mem_image.mp he2 with ⟨y, hyI, hy_eq⟩
  have hside : strictSide (siteToPoint x) (siteToPoint y) := by
    rw [hx_eq, hy_eq, strictSide_iff]
    rcases (mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Or.inl h1, h2⟩
    · right; exact ⟨h1, Or.inl h2⟩
  have hdist : gridDist x y = 1 := (gridDist_eq_one_iff_strictSide x y).mpr hside
  obtain ⟨r, hr_m⟩ := internal_edge hσ s hdist
  -- Since both `matchingEdges` and `gridNNEdges` orient edges in increasing coordinate order,
  -- only `(x, y)` can appear!
  have hxy_m : (x, y) ∈ matchingEdges L (σ (s + r.1)) := by
    rcases hr_m with h1 | h2
    · exact h1
    · exfalso
      have hp_inc := (mem_filter.mp hp).2
      rw [← hx_eq, ← hy_eq] at hp_inc
      have hme_inc : y.1.1 + 1 = x.1.1 ∧ y.2.1 = x.2.1 ∨ y.1.1 = x.1.1 ∧ y.2.1 + 1 = x.2.1 := by
        unfold matchingEdges at h2
        split at h2
        · have h := mem_horizMatching.mp h2; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
        · have h := mem_horizMatching.mp h2; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
        · have h := mem_vertMatching.mp h2; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
        · have h := mem_vertMatching.mp h2; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
      dsimp only [siteToPoint] at hp_inc
      rcases hp_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hme_inc with ⟨c, e⟩ | ⟨c, e⟩ <;> omega
  have hG : inTerminalG V P d (s + r.1) (x, y) := by
    obtain ⟨hx,fx⟩ := mem_filter.mp hxI
    obtain ⟨hy,fy⟩ := mem_filter.mp hyI
    exact ⟨hx, hy, farFrom_mono fx (by omega), farFrom_mono fy (by omega)⟩
  exact List.mem_flatMap.mpr ⟨r.val,List.mem_range.mpr r.isLt,
    List.mem_filterMap.mpr ⟨(x, y), hxy_m, by rw [if_pos hG, hx_eq, hy_eq]⟩⟩


end
end Paper.ReviewS8squareCyclic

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


/-- Retain the same graph, root set and new sites as the geometric construction.
Only the actual sweep and its length depend on the matching order. -/
theorem scheduledData {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {s : ℕ} (hs : d/2 ≤ s) (ht : s+4 ≤ d) :
    let es := ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d s 4
    ∃ r : StrictRound (B.region s),
      r.xs = (B.region (s+4) \ B.region s).toList ∧
      r.g = es.length ∧ r.e = listEdgeFn es ∧
      r.E = gridNNEdges (B.region s) ∧
      r.xs.length ≤ 768*B.b*d ∧ r.roots.card ≤ 1+192*B.b*d ∧ r.E.card ≤ 2*B.sites.card := by
  intro es
  obtain ⟨r,hxs,_,_,hE,ha,hb,hc⟩ := B.data h hs ht
  let q : StrictRound (B.region s) := {
    r with
    e := listEdgeFn es
    g := es.length
    cover := by
      intro p hp
      rw [hE] at hp
      have hmem : p ∈ es := ReviewS8squareCyclic.sweep_cover hσ hp
      obtain ⟨idx,hidx⟩ := List.get_of_mem hmem
      exact ⟨idx.1,idx.2,by rw [listEdgeFn,dif_pos idx.2]; exact hidx⟩
  }
  exact ⟨q,hxs,rfl,rfl,hE,ha,hb,hc⟩

theorem scheduledRoundCost (h : Regime L d K) {s : ℕ} (r : StrictRound (B.region s))
    (hx : r.xs.length ≤ 768*B.b*d) (hr : r.roots.card ≤ 1+192*B.b*d)
    (he : r.E.card ≤ 2*B.sites.card) :
    strictRoundCost r (forwardAlpha d) (forwardT d) ≤ forwardRoundB B.b d K := by
  have hE := he.trans (Nat.mul_le_mul_left 2 (B.sites_size h))
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hx)
    (log_nonneg (by norm_num))) (mul_le_mul_of_nonneg_left
      (add_le_add (by exact_mod_cast hr) (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hE) (exp_pos _).le)) h.pos.le)


end
end Paper.ReviewSlide.Box
