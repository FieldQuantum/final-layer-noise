import Paper.ReviewSlideCyclicMoment

/-!
# Walsh projection in the physical model for every cyclic order
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

open Paper.SpecialUnitary

namespace Setup
variable (S : Setup σ L d K r) (M : Finset (Site L))

theorem averaged_projection :
    Integrable (fun U => S.plan.projectionL1 M (born σ L d U))
      (circuitHaar (Index σ L d)) ∧
    (∫ U, S.plan.projectionL1 M (born σ L d U) ∂circuitHaar (Index σ L d)) =
      S.projectedNorm M := by
  have hi := (stat_int (ν := ShellCut.flipMeasure σ L d M)
    (flip_stat (flip_scaled (ShellCut.table_flipLaw σ L d M) (S.plan.selector M)))).abs
  unfold ShellCut.flipMeasure at hi
  unfold Plan.projectionL1 projectedNorm avgNorm ShellCut.flipMeasure
  simp only [S.plan.project_eq M _ (List.finRange r) (fun i => List.mem_finRange i)]
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm⟩

theorem physical_projection (W : Site L → Gate Qubit) :
    Integrable (fun U => S.plan.projectionL1 M (measurement σ L d W U))
      (productHaar (Index σ L d)) ∧
    (∫ U, S.plan.projectionL1 M (measurement σ L d W U) ∂productHaar (Index σ L d)) =
      S.projectedNorm M := by
  have hd := S.plan.regime.hd
  have hL : 2 ≤ L := by
    have hn := S.plan.regime.hN
    unfold Paper.ReviewSlide.count at hn
    have hk := S.plan.regime.hK
    rw [Nat.le_div_iff_mul_le (by positivity)] at hn
    exact le_trans (by nlinarith : 2 ≤ 1 * (20*d*K)) hn
  have hd4 : 4 ≤ d := by omega
  unfold measurement
  simp only [state_absorb_singles S.cyclic hL hd4]
  obtain ⟨hi,he⟩ := S.averaged_projection M
  rw [← he]
  exact born_transfer (S.plan.projectionL1 M) hi
    (absorbFactor (edges σ L d) (edges_touching_nonempty S.cyclic hL hd4) W)

/-- The unrounded estimate on the actual Haar product law, before any
asymptotic depth threshold is imposed. -/
theorem physical_mass (W : Site L → Gate Qubit) :
    Integrable (fun U => familyL1 S.plan.box M (measurement σ L d W U))
      (productHaar (Index σ L d)) ∧
    (∫ U, familyL1 S.plan.box M (measurement σ L d W U) ∂productHaar (Index σ L d)) ≤
      ∏ i, (S.plan.box i).scheduledAmplitude σ := by
  obtain ⟨hi,he⟩ := S.physical_projection M W
  simp only [S.plan.projectionL1_eq] at hi he
  exact ⟨hi,he.le.trans (S.amplitude_product M)⟩

end Setup

end
end Paper.ReviewSlideCyclic
