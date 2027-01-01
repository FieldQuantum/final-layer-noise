import Paper.RoutePackingAverage
import Paper.SquareFarAffinity

/-!
# S8. A one-site bias from the pulled-back readout effect
-/

set_option autoImplicit false

namespace Paper.RouteInterior
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.SpecialUnitary Paper.SquareFar Paper.SquareFar.Scheduled
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open scoped Paper.SquareFar
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}

/-- Cancel the gates outside the selected site by pulling the noisy
measurement effect all the way to the all-zero input. -/
theorem local_readout (U : CycleCircuit.Gates σ L d) (i : Site L) (b : Bool)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    single (noisyBorn (depolarizingChannel γ h0 h1) (CycleCircuit.state σ L d U)) i b =
      (1-γ) * single (bornProb (localState U i)) i b + γ/2 := by
  have he : single (noisyBorn (depolarizingChannel γ h0 h1) (CycleCircuit.state σ L d U)) i b =
      single (noisyBorn (depolarizingChannel γ h0 h1) (localState U i)) i b := by
    apply Complex.ofReal_injective
    rw [← RoutePacking.one_expectation, ← RoutePacking.one_expectation,
      ← RoutePacking.back_expectation, RoutePacking.back_local U (RoutePacking.one_support γ i b).gates]
    exact (Paper.LightCone.applyGateList_adjoint _ (packed_proper U (localList σ d i)) _ _).symm
  rw [he, noisyBorn_depolarizing, single_depol (bornProb_sum _ (localState_norm U i))]

/-- On the identity neighborhood the selected circuit assigns the entire
all-zero string probability at least (15/16)². No gate outside the site’s
backward cone is required to be close to identity. -/
theorem local_zero_string {i : Site L} {U : Ensemble σ L d} (hu : U ∈ goodGates σ d i) :
    (15/16 : ℝ)^2 ≤ bornProb (localState (embed U) i) (fun _ => false) := by
  let x := configBoolEquiv (Site L) (fun _ => false)
  let gs := (localList σ d i).map (packed (embed U))
  have hg : ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ ∀ a b,
      ‖g.2.2.val a b - (1 : Gate EdgeSpace).val a b‖ ≤ threshold d := by
    intro g h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨(wire_spec k).1, fun a b => (hu k (List.mem_toFinset.mpr hk) a b).le⟩
  have he := list_displacement (ketZero_normSq (Site L)) gs hg x
  rw [show gs.length = (localList σ d i).length by simp [gs],
    show ketZero (Site L) x = 1 by simp [ketZero,x,configBoolEquiv,boolToQubit]] at he
  have ht := (abs_norm_sub_norm_le (applyGateList gs (ketZero (Site L)) x) 1).trans
    (he.trans (displacement_bound σ d i))
  rw [norm_one] at ht
  exact pow_le_pow_left₀ (by norm_num)
    (show (15/16:ℝ) ≤ ‖applyGateList gs (ketZero (Site L)) x‖ by linarith [(abs_le.mp ht).1]) 2

theorem biased_readout {i : Site L} {U : Ensemble σ L d} (hu : U ∈ goodGates σ d i)
    (h0 : 0 ≤ γ) (hg : γ ≤ 1/3) : 3/4 ≤ zeroProb σ d γ i U := by
  have h1 : γ ≤ 1 := by linarith
  have h := local_readout (embed U) i false h0 h1
  rw [noisyBorn_depolarizing] at h
  change 3/4 ≤ single (depol γ (bornProb (CycleCircuit.state σ L d (embed U)))) i false
  rw [h]
  let p := bornProb (localState (embed U) i)
  have hp : p (fun _ => false) ≤ single p i false := by
    have hw := single_le_sum (f := fun z : Site L → Bool => p z *
      (if z i = false then 1 else 0)) (fun z _ =>
        mul_nonneg (bornProb_nonneg _ _) (by split <;> norm_num)) (mem_univ (fun _ => false))
    simpa only [if_true,mul_one,single] using hw
  have he := mul_le_mul_of_nonneg_left ((local_zero_string hu).trans hp) (sub_nonneg.mpr h1)
  change 3/4 ≤ (1-γ) * single p i false + γ/2
  linarith

/-- The entire open event is a cylinder in the independent Haar coordinates. -/
theorem goodGates_open (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) :
    IsOpen (goodGates σ d i) := by
  unfold goodGates
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    (nearIdentity_open d).preimage (continuous_apply k)

/-- The bias event is paid for once per selected site. -/
theorem affinity_gap (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) (h0 : 0 ≤ γ) (hg : γ ≤ 1/3) :
    (∫ U, affinity (zeroProb σ d γ i U) ∂productHaar (CycleCircuit.Index σ L d)) ≤ 1 - gap d := by
  let μ := productHaar (CycleCircuit.Index σ L d)
  let E := goodGates σ d i
  let c := 1 - affinity (3/4)
  have he : MeasurableSet E := (goodGates_open σ d i).measurableSet
  have hi : Integrable (E.indicator (fun _ => c)) μ := (integrable_const c).indicator he
  have hf : Integrable (fun U => affinity (zeroProb σ d γ i U)) μ :=
    (continuous_affinity.comp (continuous_zeroProb _ _ _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ U, 1 - E.indicator (fun _ => c) U ∂μ := by
      refine integral_mono hf ((integrable_const 1).sub hi) fun U => ?_
      obtain ⟨hp,hp'⟩ := zeroProb_bounds h0 (by linarith) i U
      by_cases hu : U ∈ E
      · rw [Set.indicator_of_mem hu]
        have ha := affinity_antitone (p := 3/4) (by norm_num) (biased_readout hu h0 hg) hp'
        unfold c
        linarith
      · rw [Set.indicator_of_not_mem hu, sub_zero]
        exact affinity_le_one hp hp'
    _ = 1 - μ.real E * c := by
      rw [integral_sub (integrable_const _) hi, integral_const, measureReal_univ_eq_one,
        one_smul, integral_indicator_const _ he, smul_eq_mul]
    _ ≤ 1 - gap d := sub_le_sub_left
      (mul_le_mul_of_nonneg_right (goodGates_lower σ d i)
        (sub_nonneg.mpr affinity_three_quarters_lt.le)) _

end
end Paper.RouteInterior
