import Paper.ReviewSlidePurity

/-!
# Moving the auxiliary gate average from states onto swap observables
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
variable {V : Type} [DecidableEq V] [Fintype V]

theorem update_adjoint (e : V × V) (c f : Word V → ℝ) :
    ∑ p, c p * pauliUpdate f e p = ∑ p, pauliUpdate c e p * f p := by
  simp only [pauliUpdate,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [layer_symm]; ring

theorem run_adjoint (es : List (V × V)) (c f : Word V → ℝ) :
    ∑ p, c p * pauliRun es f p = ∑ p, pauliRun es.reverse c p * f p := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    change (∑ p, c p * pauliRun es (pauliUpdate f e) p) = _
    rw [ih,update_adjoint,List.reverse_cons]
    simp only [pauliRun,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem fixed_square (W : V → Gate Qubit) (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (p : Word V) :
    (∫ U : GateTable es, pauliSquare (Auxiliary.evolve es (W,U)) p ∂circuitHaar (Fin es.length)) =
      pauliRun es (pauliSquare (productInput W)) p := by
  let μ := Measure.dirac ()
  let ψ := fun _ : Unit => pure (productInput W)
  let z := fun _ : Unit => (1:ℝ)
  let F := heisAvg μ ψ z es
  have hn (i : Unit) : ∑ x, ∑ a, ‖ψ i x a‖^2 = 1 := by
    simp only [Fintype.sum_unique,ψ,Paper.AllToAll.pure]
    exact Auxiliary.product_normalized W
  have h (k) (hk : k < es.length) :
      F k = pauliUpdate (F (k+1)) (es.get ⟨es.length-1-k, by omega⟩) := by
    have ht := heisAvg_haarPass μ ψ hn (fun _ _ => measurable_const) z
      (by intro a; simp [z]) es hp k hk
    exact funext (haar_transport ht)
  have hend : F es.length = pauliSquare (productInput W) := by
    funext q
    unfold F
    rw [heisAvg_end]
    change (∫ _i : Unit, pauliSquare (productInput W) q ∂μ) = _
    simp
  have hstart : F 0 p = ∫ U : GateTable es, pauliSquare (Auxiliary.evolve es (W,U)) p
      ∂circuitHaar (Fin es.length) := by
    change (∫ _i : Unit, (∫ U : GateTable es, pauliSquare (Auxiliary.evolve es (W,U)) p
      ∂circuitHaar (Fin es.length)) ∂μ) = _
    simp
  rw [← hstart, transport_list es F h, hend]



theorem square_integrable (W : V → Gate Qubit) (es : List (V × V)) (p : Word V) :
    Integrable (fun U : GateTable es => pauliSquare (Auxiliary.evolve es (W,U)) p)
      (circuitHaar (Fin es.length)) := by
  have hc : Continuous (fun U : GateTable es => moment (Auxiliary.evolve es (W,U)) p) :=
    (continuous_moment p).comp ((Auxiliary.continuous_evolve es).comp
      (continuous_const.prodMk continuous_id))
  exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def asDensity (ψ : State V) := jointDensity (pure ψ)

def traceTest (ψ : State V) (A : Mat (Paper.ShellCut.Copies V)) :=
  (((asDensity ψ ⊗ₖ asDensity ψ) * A).trace).re

theorem swap_test (ψ : State V) (H : Finset V) :
    traceTest ψ (F H) = ∑ p, swapCoeff H p * pauliSquare ψ p := by
  rw [traceTest,F,swap_trace_expansion,Complex.re_sum]
  apply sum_congr rfl
  intro p _
  have hr := signed_trace_real (jointDensity_pos (pure ψ)) p (fun _ : Unit => 1)
  unfold asDensity
  rw [hr,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re,jointDensity_pauli]
  rfl

theorem output_test (ψ : State V) (U : Finset V) :
    traceTest ψ (O U) = ∑ p, relaxed U p * pauliSquare ψ p := by
  have h : traceTest ψ (O U) = ∑ H, seed U H * traceTest ψ (F H) := by
    rw [traceTest,O,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
    apply sum_congr rfl
    intro H _
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  rw [h]
  simp_rw [swap_test,relaxed_expansion,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem fixed_trace (W : V → Gate Qubit) (es : List (V × V))
    (hp : ∀ e ∈ es, e.1 ≠ e.2) (U : Finset V) :
    (∫ G : GateTable es, traceTest (Auxiliary.evolve es (W,G)) (O U)
      ∂circuitHaar (Fin es.length)) =
      ∑ H, swapRun es.reverse (seed U) H * traceTest (productInput W) (F H) := by
  simp_rw [output_test]
  rw [integral_finset_sum _ (fun p _ => (square_integrable W es p).const_mul _)]
  simp_rw [integral_const_mul,fixed_square W es hp]
  rw [run_adjoint,show relaxed U = expand (seed U) from funext (relaxed_expansion _),
    run_expand _ (fun e he => hp e (List.mem_reverse.mp he))]
  simp only [expand,swap_test,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end
end Paper.ReviewSlide
