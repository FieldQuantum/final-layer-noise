import Paper.ReviewSlideMidpoint
import Paper.ReviewDepthCountPurity

/-!
# Realizing the growing collision coefficients on the auxiliary quantum register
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

open Paper.DepthProof Paper.DepthProof.Moment Paper.ShellCut Paper.AllToAll
open scoped Kronecker

theorem forward_haar {V : Labels} (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    HaarMoment V es (forwardCoeff V es) :=
  realize he (fun f => (forward_test es he f).symm)

theorem purity_exact {V : Labels} (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) (Y : Labels) (hy : Y ⊆ V) :
    ∃ ks : List (↥V × ↥V), ks.map project = es ∧ (∀ e ∈ ks, e.1 ≠ e.2) ∧
      ((∑ S ∈ V.powerset, forwardCoeff V es S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card : ℝ) : ℂ) =
        ∫ ξ, ((reducedOn (wires V Y) (density (Auxiliary.evolve ks ξ)))^2).trace
          ∂Auxiliary.law ks := by
  rw [← trace_dist hy]
  exact (forward_haar es he).average_purity Y hy

theorem evaluation_exact {V U : Labels} (hu : U ⊆ V) (a : Labels → ℝ) :
    (omega V a * O (wires V U)).trace =
      ((∑ S ∈ V.powerset, a S * (1/2:ℝ)^(S \ U).card : ℝ) : ℂ) := by
  rw [trace_output hu]
  congr 1
  exact sum_congr rfl fun S hs => by rw [output_overlap hu (mem_powerset.mp hs)]

theorem product_basis_trace {V : Labels} (W : ↥V → Gate Qubit) (H : Finset ↥V) :
    let ρ := jointDensity (pure (productInput W))
    ((ρ ⊗ₖ ρ) * F H).trace = 1 := by
  intro ρ
  have hf : basis V (sites H) = F H := by rw [basis,sites,wires_image]
  rw [←hf,basis_trace]
  exact product_swap H W

namespace Box
variable {L d K : ℕ} (B : Box L d K)

theorem slice (s : ℕ) :
    HaarMoment (B.region s) (B.upper s) (forwardCoeff (B.region s) (B.upper s)) :=
  forward_haar _ (B.upper_inside _)

theorem output_trace (h : Regime L d K) :
    (omega (B.region d) (forwardCoeff (B.region d) (B.upper d)) *
      O (wires (B.region d) B.support)).trace = (B.midpoint B.support : ℂ) := by
  rw [evaluation_exact (B.support_region h),B.dual_evaluation h]

end Box

end
end Paper.ReviewSlide
