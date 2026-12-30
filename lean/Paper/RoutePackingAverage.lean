import Paper.RoutePacking
import Paper.SquareFarIndependence

/-!
# The second use of disjointness in S8

The random variables are now the whole binary marginal laws, indexed by
the selected sites. They are functions of disjoint gate coordinates in
the product SU(4) Haar ensemble.
-/

set_option autoImplicit false

namespace Paper.RoutePacking
open Finset MeasureTheory ProbabilityTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SpecialUnitary
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.Sampler (marginalDist)
open Paper.SquareFar (Separated single depol noisyBorn_depolarizing
  OnKeys integral_prod_local independent_local)
open Paper.SquareFar.Scheduled (keys keys_disjoint)
open scoped Paper.SquareFar
noncomputable section

variable {L d : ℕ} {J : Finset (Site L)} {γ : ℝ}

private theorem local_law (σ : ℕ → Fin 4) (d : ℕ) (i : Site L)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    OnKeys (keys σ d i) (fun U : Index σ L d → SU4 =>
      single (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed U))) i) := by
  intro U W h
  funext b
  exact one_probability_local (U := embed U) (W := embed W)
    (fun k hk => congrArg Subtype.val (h k hk)) h0 h1 b

theorem continuous_marginal (σ : ℕ → Fin 4) (d : ℕ) (i : Site L)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Continuous (fun U : Index σ L d → SU4 =>
      single (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed U))) i) := by
  have he : Continuous (embed (ι := Index σ L d)) :=
    continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)
  refine continuous_pi fun b => ?_
  simp only [noisyBorn_depolarizing]
  unfold single depol push
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_finset_sum _ fun x _ =>
      ((born_continuous σ L d x).comp he).mul continuous_const).mul continuous_const

/-- Independence of the probability vectors themselves under the circuit
average. The only gate-dependence argument is the operator cancellation. -/
theorem independent_marginals (σ : ℕ → Fin 4) (hj : Separated d J)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    iIndepFun (fun (i : ↥J) (U : Index σ L d → SU4) =>
      single (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed U))) i.val)
      (productHaar (Index σ L d)) := by
  apply independent_local haarSU4 (fun i : ↥J => keys σ d i.val)
  · intro i j hne
    exact keys_disjoint (hj i i.property j j.property (fun e => hne (Subtype.ext e)))
  · exact fun i => local_law σ d i.val h0 h1
  · exact fun i => (continuous_marginal σ d i.val h0 h1).measurable

/-- First factor the conditional string probability at fixed gates. Only
then factor its expectation under the independent gate coordinates. -/
theorem average_string (σ : ℕ → Fin 4) (hj : Separated d J)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (z : ↥J → Bool) :
    let μ := productHaar (Index σ L d)
    let P := fun U : Index σ L d → SU4 =>
      noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed U))
    Integrable (fun U => marginalDist (P U) J z) μ ∧
    (∫ U, marginalDist (P U) J z ∂μ) =
      ∏ i : ↥J, ∫ U, single (P U) i.val (z i) ∂μ := by
  intro μ P
  let f := fun (i : ↥J) (U : Index σ L d → SU4) => single (P U) i.val (z i)
  have hp (U) : marginalDist (P U) J z = ∏ i : ↥J, f i U :=
    fixed_string (embed U) hj h0 h1 z
  simp_rw [hp]
  constructor
  · have hc : Continuous (fun U => ∏ i : ↥J, f i U) := continuous_finset_prod _
      (fun i _ => (continuous_apply (z i)).comp (continuous_marginal σ d i.val h0 h1))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · apply integral_prod_local haarSU4 (fun i : ↥J => keys σ d i.val) f univ
    · intro i _ j _ hne
      exact keys_disjoint (hj i i.property j j.property (fun e => hne (Subtype.ext e)))
    · intro i _ U W he
      exact congrFun (local_law σ d i.val h0 h1 U W he) (z i)

end
end Paper.RoutePacking
