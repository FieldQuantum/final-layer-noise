import Paper.ReviewSlideOutput

/-!
# Equality of the fixed and Haar product-input traces with the midpoint mass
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
variable {V U : Labels}

theorem projected_mass (ks : List (↥V × ↥V)) (_hp : ∀ e ∈ ks, e.1 ≠ e.2)
    (hu : U ⊆ V) :
    (∑ H, swapRun ks (seed (wires V U)) H) =
      ∑ S ∈ V.powerset, flowList V (ks.map project) (seedPts V U) S := by
  have h := project_eval ks (seed (wires V U)) (fun _ => 1)
  have he : ∀ e ∈ ks.map project, e.1 ∈ V ∧ e.2 ∈ V := by
    intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    exact ⟨k.1.2,k.2.2⟩
  have h' := flowList_adjoint _ he (seedPts V U) (fun _ => 1)
  simp only [mul_one] at h h'
  rw [h,h']
  refine sum_bij' (fun H _ => sites H) (fun S _ => wires V S)
    (fun H _ => mem_powerset.mpr (sites_subset H)) (fun _ _ => mem_univ _)
    (fun H _ => wires_image V H) (fun _ hS => image_wires (mem_powerset.mp hS)) ?_
  intro H _
  have hh := seed_wires (sites_subset H) hu
  rw [sites,wires_image] at hh
  rw [hh]
  rfl

theorem product_evaluation (ks : List (↥V × ↥V)) (hp : ∀ e ∈ ks, e.1 ≠ e.2)
    (hu : U ⊆ V) (W : ↥V → Gate Qubit) :
    (∫ G : GateTable ks, traceTest (Auxiliary.evolve ks (W,G)) (O (wires V U))
      ∂circuitHaar (Fin ks.length)) =
      ∑ S ∈ V.powerset, flowList V (ks.map project).reverse (seedPts V U) S := by
  rw [fixed_trace W ks hp,←List.map_reverse,←projected_mass _
    (fun e he => hp e (List.mem_reverse.mp he)) hu]
  refine sum_congr rfl fun H _ => ?_
  have h : traceTest (productInput W) (F H) = 1 := by
    rw [traceTest,asDensity,product_basis_trace W H,Complex.one_re]
  rw [h,mul_one]

theorem haar_product_evaluation (ks : List (↥V × ↥V)) (hp : ∀ e ∈ ks, e.1 ≠ e.2)
    (hu : U ⊆ V) :
    (∫ ξ, traceTest (Auxiliary.evolve ks ξ) (O (wires V U)) ∂Auxiliary.law ks) =
      ∑ S ∈ V.powerset, flowList V (ks.map project).reverse (seedPts V U) S := by
  have hi : Integrable (fun ξ => traceTest (Auxiliary.evolve ks ξ) (O (wires V U)))
      (Auxiliary.law ks) := by
    simp_rw [output_test]
    refine integrable_finset_sum _ fun p _ => Integrable.const_mul ?_ _
    simpa only [pauliSquare,moment,pow_two] using Auxiliary.integrable_mixed ks p p
  rw [Auxiliary.law,integral_prod _ hi]
  simp_rw [product_evaluation ks hp hu]
  simp

namespace Box
variable {L d K : ℕ} (B : Box L d K)

/-- The input rotation may be any fixed family. The same equality holds
when the input rotations themselves are Haar-random. -/
theorem laboratory (h : Regime L d K) :
    ∃ ks : List (↥(B.region d) × ↥(B.region d)),
      ks.map project = B.upper d ∧ (∀ e ∈ ks, e.1 ≠ e.2) ∧
      (∀ W : ↥(B.region d) → Gate Qubit,
        (∫ G : GateTable ks, traceTest (Auxiliary.evolve ks (W,G))
          (O (wires (B.region d) B.support)) ∂circuitHaar (Fin ks.length)) =
          B.midpoint B.support) ∧
      (∫ ξ, traceTest (Auxiliary.evolve ks ξ) (O (wires (B.region d) B.support))
        ∂Auxiliary.law ks) = B.midpoint B.support := by
  obtain ⟨ks,hk,hp⟩ := localize _ (B.upper_inside d)
  refine ⟨ks,hk,hp,?_,?_⟩
  · intro W
    rw [product_evaluation ks hp (B.support_region h) W,hk,
      duality (B.support_region h) _ (B.upper_inside _),B.dual_evaluation h]
  rw [haar_product_evaluation ks hp (B.support_region h),hk,
    duality (B.support_region h) _ (B.upper_inside _),B.dual_evaluation h]

end Box

end
end Paper.ReviewSlide
