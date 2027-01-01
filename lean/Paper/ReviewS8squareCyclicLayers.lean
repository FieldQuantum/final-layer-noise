import Paper.ReviewSlideRect

/-!
# Terminal layers of a rectangle in an arbitrary cyclic order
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

/-- Gates of `G` in a single physical layer `ℓ`, mapped to `Edge = Point × Point`. -/
def layerEdgesPts (σ : ℕ → Fin 4) {L : ℕ} (V P_star : Finset (Site L)) (d ℓ : ℕ) : List Edge :=
  (matchingEdges L (σ ℓ)).filterMap fun e =>
    if inTerminalG V P_star d ℓ e then some (siteToPoint e.1, siteToPoint e.2) else none

/-- Gates of `G` across physical layers `a, a + 1, ..., a + len - 1` in forward order. -/
def forwardLayersPts (σ : ℕ → Fin 4) {L : ℕ} (V P_star : Finset (Site L)) (d a len : ℕ) : List Edge :=
  (List.range len).flatMap fun j => layerEdgesPts σ V P_star d (a + j)

theorem layerEdgesPts_in_growRegion {σ : ℕ → Fin 4} {L : ℕ} {V P_star : Finset (Site L)} {d ℓ s : ℕ}
    (hle : ℓ + 1 ≤ s) {e : Edge} (he : e ∈ layerEdgesPts σ V P_star d ℓ) :
    e.1 ∈ (growRegion V P_star d s).image siteToPoint ∧
    e.2 ∈ (growRegion V P_star d s).image siteToPoint ∧
    e.1 ≠ e.2 := by
  rcases List.mem_filterMap.mp he with ⟨e_phys, hm, hsome⟩
  split_ifs at hsome with hG
  injection hsome with hEq
  subst hEq
  have hdt : d - s ≤ d - (ℓ + 1) := by omega
  have hprop := matchingEdges_proper hm
  refine ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hG.1, farFrom_mono hG.2.2.1 hdt⟩),
          mem_image_of_mem _ (mem_filter.mpr ⟨hG.2.1, farFrom_mono hG.2.2.2 hdt⟩),
          fun heq => hprop.1 (siteToPoint_injective L heq)⟩

theorem forwardLayersPts_add (σ : ℕ → Fin 4) {L : ℕ} (V P_star : Finset (Site L)) (d a m n : ℕ) :
    forwardLayersPts σ V P_star d a (m + n) =
      forwardLayersPts σ V P_star d a m ++ forwardLayersPts σ V P_star d (a + m) n := by
  unfold forwardLayersPts
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1; apply List.flatMap_congr; intro j _; rw [Nat.add_assoc]


theorem layerEdgesPts_matching (σ : ℕ → Fin 4) {L : ℕ} (V P_star : Finset (Site L)) (d ℓ : ℕ) :
    (∀ e ∈ layerEdgesPts σ V P_star d ℓ, ptDist e.1 e.2 = 1) ∧
    (layerEdgesPts σ V P_star d ℓ).Pairwise
      (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
  have hnodup_m := matchingEdges_nodup L (σ ℓ)
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_filterMap.mp he with ⟨ep, hm, hsome⟩
    split_ifs at hsome with _
    injection hsome with hEq; subst hEq
    rw [ptDist_siteToPoint]
    exact (matchingEdges_proper hm).2
  · unfold layerEdgesPts
    have hpw_m : (matchingEdges L (σ ℓ)).Pairwise
        (fun ep₁ ep₂ => ep₁.1 ≠ ep₂.1 ∧ ep₁.1 ≠ ep₂.2 ∧ ep₁.2 ≠ ep₂.1 ∧ ep₁.2 ≠ ep₂.2) :=
      List.Pairwise.imp_of_mem (fun {a b} ha hb hne => matchingEdges_disjoint ha hb hne) hnodup_m
    refine List.Pairwise.filterMap (f := fun e => if inTerminalG V P_star d ℓ e
        then some (siteToPoint e.1, siteToPoint e.2) else none) ?_ hpw_m
    intro ep₁ ep₂ hdisj e₁ he₁ e₂ he₂
    dsimp only at he₁ he₂
    rw [Option.mem_def] at he₁ he₂
    split_ifs at he₁ he₂
    injection he₁ with h1; injection he₂ with h2; subst h1; subst h2
    exact ⟨fun h => hdisj.1 (siteToPoint_injective L h),
           fun h => hdisj.2.1 (siteToPoint_injective L h),
           fun h => hdisj.2.2.1 (siteToPoint_injective L h),
           fun h => hdisj.2.2.2 (siteToPoint_injective L h)⟩

/-- The four consecutive layers starting at any time contain every nearest-neighbour edge. -/
theorem internal_edge {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ)
    {L : ℕ} (t : ℕ) {x y : Site L} (hxy : gridDist x y = 1) :
    ∃ r : Fin 4,
      (x, y) ∈ matchingEdges L (σ (t + r.1)) ∨
      (y, x) ∈ matchingEdges L (σ (t + r.1)) := by
  obtain ⟨m, hm⟩ := matchingEdges_cover_nn hxy
  obtain ⟨perm,hperm⟩ := hσ t
  refine ⟨perm.symm m, ?_⟩
  rw [hperm, perm.apply_symm_apply]
  exact hm


end
end Paper.ReviewS8squareCyclic
