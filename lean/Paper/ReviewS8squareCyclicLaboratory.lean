import Paper.ReviewS8squareCyclicMidpoint
import Paper.ReviewSlideCyclicSupport
import Paper.ReviewSlideAuxiliary

/-!
# Scheduled collision coefficients and the product-state trace identities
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


open Paper.DepthProof Paper.DepthProof.Moment Paper.ShellCut Paper.AllToAll
variable (σ : ℕ → Fin 4)

theorem scheduledSlice_cap (s : ℕ) :
    ∀ Y ∈ (B.region s).powerset,
      0 ≤ forwardCoeff (B.region s) (B.scheduledUpper σ s) Y ∧
      forwardCoeff (B.region s) (B.scheduledUpper σ s) Y ≤ 1 :=
  forward_cap (B.scheduledUpper σ s) (B.scheduledInside σ s)

theorem scheduledSlice (s : ℕ) :
    HaarMoment (B.region s) (B.scheduledUpper σ s) (forwardCoeff (B.region s) (B.scheduledUpper σ s)) :=
  forward_haar _ (B.scheduledInside σ _)

theorem scheduledOutput_trace (h : Regime L d K) :
    (omega (B.region d) (forwardCoeff (B.region d) (B.scheduledUpper σ d)) *
      O (wires (B.region d) (B.scheduledSupport σ))).trace = (B.scheduledMidpoint σ (B.scheduledSupport σ) : ℂ) := by
  rw [evaluation_exact (B.scheduledSupport_region σ h),B.scheduledDual σ _ (B.scheduledSupport_region σ h)]

/-- The input rotation may be any fixed family. The same equality holds
when the input rotations themselves are Haar-random. -/
theorem scheduledLaboratory (h : Regime L d K) :
    ∃ ks : List (↥(B.region d) × ↥(B.region d)),
      ks.map project = B.scheduledUpper σ d ∧ (∀ e ∈ ks, e.1 ≠ e.2) ∧
      (∀ W : ↥(B.region d) → Gate Qubit,
        (∫ G : GateTable ks, traceTest (Auxiliary.evolve ks (W,G))
          (O (wires (B.region d) (B.scheduledSupport σ))) ∂circuitHaar (Fin ks.length)) =
          B.scheduledMidpoint σ (B.scheduledSupport σ)) ∧
      (∫ ξ, traceTest (Auxiliary.evolve ks ξ) (O (wires (B.region d) (B.scheduledSupport σ)))
        ∂Auxiliary.law ks) = B.scheduledMidpoint σ (B.scheduledSupport σ) := by
  obtain ⟨ks,hk,hp⟩ := localize _ (B.scheduledInside σ d)
  refine ⟨ks,hk,hp,?_,?_⟩
  · intro W
    rw [product_evaluation ks hp (B.scheduledSupport_region σ h) W,hk,
      duality (B.scheduledSupport_region σ h) _ (B.scheduledInside σ _),B.scheduledDual σ _ (B.scheduledSupport_region σ h)]
  rw [haar_product_evaluation ks hp (B.scheduledSupport_region σ h),hk,
    duality (B.scheduledSupport_region σ h) _ (B.scheduledInside σ _),B.scheduledDual σ _ (B.scheduledSupport_region σ h)]



end
end Paper.ReviewSlide.Box
