import Paper.RouteSwapTensorPurify
import Paper.RouteSwapTensorZ

/-!
# Exact mixed-input twirl for a physical S11 cut

The same density matrix is used before and after the Haar update. The
ensemble is purified once and the label is never measured by a retained
gate. This preserves all cross terms between the ensemble branches.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset FinalLayer MeasureTheory Paper.HaarMeasure Paper.Circuit
open Paper.ShellCut Paper.CircuitDisintegration Paper.DepthProof.Conditional
open scoped Classical ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d) (ρ : Ensemble L)

theorem observation_measurable (T : Finset (Site L)) :
    Measurable (fun U => (mixedObservation C T ρ U) ^ 2) := by
  unfold mixedObservation
  exact (Finset.measurable_sum _ fun j _ => measurable_const.mul
    ((continuous_observed C T).comp (continuous_const.prodMk continuous_id)).measurable).pow_const _

theorem observation_integrable (T : Finset (Site L)) :
    Integrable (fun U => (mixedObservation C T ρ U) ^ 2) (circuitHaar ↥C.retained) := by
  refine integrable_of_bounded_measurable (C := 1) (observation_measurable C ρ T) ?_
  intro U
  have h : |mixedObservation C T ρ U| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ρ.prob.le)
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_of_nonneg (ρ.nonneg j)]
    exact mul_le_of_le_one_right (ρ.nonneg j) (observed_le C T (ρ.unit j) U)
  simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

variable (M : Finset (Site L)) (keep : Finset ↥(C.allowed ∩ M) → Prop)

theorem observation_eq (a : C.Pattern M) (S : Finset C.Wire) (U : Table C) :
    (form (reduced
      (applyPrefixAux C.activeList C.activeList.length le_rfl U (amplify C ρ ρ.ψ))
      (fun b => C.sign M a b.2)) (wordZ S)).re =
    mixedObservation C (sites C M a S) ρ (draw C U) := by
  rw [gates_amplify,amplify_form]
  simp only [vector_Z,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mixedObservation,observed]

def moment (a : C.Pattern M) :=
  heisAvg (Measure.dirac ()) (fun _ => amplify C ρ ρ.ψ) (fun b => C.sign M a b.2) C.activeList

theorem moment_start (a : C.Pattern M) (S : Finset C.Wire) :
    moment C ρ M a 0 (wordZ S) =
    ∫ U, (mixedObservation C (sites C M a S) ρ U) ^ 2 ∂circuitHaar ↥C.retained := by
  simp only [moment,heisAvg,Nat.sub_zero,integral_dirac,observation_eq]
  exact mp_integral_comp (haar_draw C) (observation_measurable C ρ _)

theorem moment_end (a : C.Pattern M) (q : Word C.Wire) :
    moment C ρ M a C.activeList.length q =
    (density C ρ * jointPauli q (C.sign M a)).trace.re ^ 2 := by
  rw [moment,heisAvg_end,integral_dirac,measuredSquare,amplify_trace]

theorem moment_pass (a : C.Pattern M) (j : ℕ) (hj : j < C.activeList.length) :
    HaarPass (serial C j) (moment C ρ M a j) (moment C ρ M a (j+1)) := by
  have h : Nonempty C.Wire := ⟨(C.activeList.get ⟨j,hj⟩).1⟩
  rw [serial,dif_pos h]
  simp only [Cut.edge,dif_pos hj]
  exact heisAvg_haarPass (Measure.dirac ()) (fun _ => amplify C ρ ρ.ψ)
    (fun _ => amplify_norm C ρ) (fun _ _ => measurable_const) _ (fun b => C.sign_bound M a b.2)
    _ C.active_proper j hj

theorem pattern_transport (a : C.Pattern M) :
    (∑ S ∈ C.family M keep a, moment C ρ M a 0 (wordZ S)) =
    ∑ q, input C M keep a q * (density C ρ * jointPauli q (C.sign M a)).trace.re ^ 2 := by
  have hs : ∀ S ∈ C.family M keep a, S ⊆ C.relaxedSites := by
    intro S hS v hv
    have he := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS).1 hv)).2
    exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp he).1⟩
  have he := output_twirl_selected (Measure.dirac ()) (fun _ => amplify C ρ ρ.ψ)
    (fun b => C.sign M a b.2) C.activeList C.active_proper C.active_touch
    C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a) hs (fun _ _ => by simp [hitsAll])
  let c := selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a)
  refine he.trans ((sweep_transport (serial C) _ c (moment C ρ M a)
    (moment_pass C ρ M a)).trans ?_)
  simp_rw [moment_end]
  rfl

/-- The full second moment, with the mixed-state expectation squared
inside the physical gate integral, agrees term for term after transport. -/
theorem mixed_transport :
    mixedCost C M keep ρ = value C M keep (density C ρ) := by
  rw [mixedCost,integral_finset_sum _ (fun S _ => observation_integrable C ρ _)]
  rw [sum_supports C M keep (fun T =>
    ∫ U, (mixedObservation C T ρ U) ^ 2 ∂circuitHaar ↥C.retained)]
  simp_rw [← moment_start,pattern_transport]
  rfl

/-- The pure input uses a single branch of the same construction. -/
theorem pure_transport {ψ : State (Site L)} (hn : normSqState ψ = 1) :
    pureCost C M keep ψ = value C M keep (jointDensity (vector C ψ)) := by
  simpa [pureCost,mixedCost,mixedObservation,density,Ensemble.single]
    using mixed_transport C (Ensemble.single ψ hn) M keep

end
end Paper.RouteSwapTensor.Transport
