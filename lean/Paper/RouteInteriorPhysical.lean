import Paper.RouteInteriorAverage
import Paper.RouteInteriorGrid

/-!
# S8. The physical overlap inequalities on the prescribed grid
-/

set_option autoImplicit false

namespace Paper.RouteInterior
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.SpecialUnitary Paper.SquareFar Paper.SquareFar.Scheduled
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open scoped Paper.SquareFar
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}

/-- First fix the entire circuit and restrict to the interior string.
Disjoint gate coordinates are used only in the following integral equality. -/
theorem grid_overlap (σ : ℕ → Fin 4) (L d : ℕ) (h0 : 0 ≤ γ) (hg : γ ≤ 1/3) :
    let J := grid L d
    let μ := productHaar (CycleCircuit.Index σ L d)
    let P := fun U : Ensemble σ L d => noisyBorn (depolarizingChannel γ h0 (by linarith))
      (CycleCircuit.state σ L d (embed U))
    let H := fun (i : ↥J) (U : Ensemble σ L d) =>
      ∑ b, Real.sqrt (single (P U) i.val b / 2)
    (∀ U, 1 - tv (P U) (uniform (Site L)) ≤ ∏ i, H i U) ∧
    (∫ U, ∏ i, H i U ∂μ) = (∏ i, ∫ U, H i U ∂μ) ∧
    1 - (∫ U, tv (P U) (uniform (Site L)) ∂μ) ≤ (∏ i, ∫ U, H i U ∂μ) ∧
    (∏ i, ∫ U, H i U ∂μ) ≤ (1 - gap d)^((L / (2*d+1))^2) := by
  have hj := grid_separated L d
  have hd : Pairwise (fun i j : ↥(grid L d) =>
      Disjoint (keys σ d i.val) (keys σ d j.val)) := by
    intro i j hne
    exact keys_disjoint (hj i i.property j j.property (fun h => hne (Subtype.ext h)))
  have h := overlap_of_effects σ (grid L d) h0 hg hd (fun U h1 z =>
    ⟨RoutePacking.fixed_string U hj h0 h1 z, fun i W he =>
      RoutePacking.one_probability_local he h0 h1 (z i)⟩)
  have h1 : γ ≤ 1 := by linarith
  dsimp only [Scheduled.meanTV] at h
  simp_rw [binary_factor σ d _ _ h0 h1, distance_eq_noisyBorn h0 h1, grid_card] at h
  exact h

/-- Finite-size statement with the exact number of selected sites. This
continues to hold when the retained interior grid has no sites at all. -/
theorem floor_bound (σ : ℕ → Fin 4) (L d : ℕ) (h0 : 0 ≤ γ) (hg : γ ≤ 1/3) :
    1 - Scheduled.meanTV σ L d γ ≤ (1 - gap d)^((L / (2*d+1))^2) := by
  obtain ⟨_,_,ha,hb⟩ := grid_overlap σ L d h0 hg
  unfold Scheduled.meanTV
  simp_rw [distance_eq_noisyBorn h0 (show γ ≤ 1 by linarith)]
  exact ha.trans hb

end
end Paper.RouteInterior
