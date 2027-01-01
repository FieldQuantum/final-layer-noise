import Paper.ReviewSlideCyclicFresh
import Paper.ReviewSlideAverageTrace

/-!
# A common exterior draw and the conditional Walsh coefficients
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

namespace Projector
open Paper.ReviewSlide.Cut (Circuit pull pull_cons outside_pull weight weight_pull joint joint_weight joint_pull
  conditional conditional_state conditional_scale conditional_trace projector pull_matrix Represents weight_trace)

open Paper.ReviewSlide.Cut (joint_sum weight_nonneg weight_sum joint_le score continuous_joint
  continuous_score)
open Matrix Paper.DepthProof.Moment Paper.AllToAll
open scoped ComplexOrder

variable {Ω : Type} [TopologicalSpace Ω]

theorem continuous_gates (ks : List (Index σ L d)) {U : Ω → Table σ L d}
    (hU : Continuous U) {φ : Ω → State (Site L)} (hφ : ∀ x, Continuous (fun u => φ u x)) :
    ∀ x, Continuous (fun u => applyGateList (gates ks (U u)) (φ u) x) := by
  induction ks using List.reverseRecOn with
  | nil => exact hφ
  | append_singleton ks k ih =>
    intro x
    have hfold (u : Ω) :
        applyGateList (gates (ks ++ [k]) (U u)) (φ u) x =
        applyGate (bond k) (U u k) (applyGateList (gates ks (U u)) (φ u)) x := by
      simp [applyGateList,gates,List.map_append,List.foldl_append]
    simp_rw [hfold]
    exact continuous_applyGate _ ((continuous_apply k).comp hU) ih x

variable (P : ShellCut.Cut σ L d) (E : Finset (Site L))

def after (U W : Table σ L d) :=
  applyGateList (gates P.indices W) (before P E U)

theorem continuous_after :
    ∀ x, Continuous (fun t : Table σ L d × Table σ L d => after P E t.1 t.2 x) :=
  continuous_gates P.indices continuous_snd
    (continuous_gates (preceding P E) continuous_fst (fun _ => continuous_const))

theorem after_weight (he : Disjoint E P.region) (e : ↥E → Bool) (U W : Table σ L d) :
    weight E e (after P E U W) = weight E e (before P E U) := by
  have hg : ∀ g ∈ gates P.indices W, g.1 ∉ E ∧ g.2.1 ∉ E := by
    intro g h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hh := P.endpoints k (P.index_mem.mp hk)
    exact ⟨disjoint_right.mp he (mem_filter.mp hh.1).1,
      disjoint_right.mp he (mem_filter.mp hh.2).1⟩
  unfold after weight
  rw [←applyGateList_projectState_comm _ hg,applyGateList_normSq _ (proper _ _)]

variable (R : Finset (Site L))

def branch (e : ↥E → Bool) (U W : Table σ L d) (z : ↥R → Bool) :=
  joint E e R z (after P E U W) / weight E e (before P E U)

theorem factor (he : Disjoint E P.region) (e : ↥E → Bool) (U W : Table σ L d) :
    (fun z => joint E e R z (after P E U W)) =
    (fun z => weight E e (before P E U) * branch P E R e U W z) := by
  funext z
  unfold branch
  by_cases hw : weight E e (before P E U) = 0
  · rw [hw,zero_mul]
    exact le_antisymm ((joint_le _ _ _ _ _).trans_eq ((after_weight P E he e U W).trans hw))
      (sum_nonneg fun _ _ => bornProb_nonneg _ _)
  exact (mul_div_cancel₀ _ hw).symm

theorem branch_continuous (e : ↥E → Bool) (U : Table σ L d) (z : ↥R → Bool) :
    Continuous (fun W => branch P E R e U W z) :=
  ((continuous_joint E e R z (continuous_after P E)).comp
    (continuous_const.prodMk continuous_id)).div_const _

variable (A : Finset (Finset ↥R))

theorem resampled (he : Disjoint E P.region) (hr : R ⊆ P.allowed) :
    (∫ U, score E R A (state σ L d U) ∂circuitHaar (Index σ L d)) =
    ∫ U, ∫ W, score E R A (after P E U W) ∂circuitHaar (Index σ L d)
      ∂circuitHaar (Index σ L d) := by
  have h₁ := (mp_fst_prob (circuitHaar (Index σ L d))
    (circuitHaar (Index σ L d))).comp (original_draws σ L d)
  have h₂ := continuous_score E R A (continuous_after P E)
  have h₃ := continuous_score E R A (state_continuous σ L d)
  have hi := h₂.integrable_of_hasCompactSupport (μ := (circuitHaar (Index σ L d)).prod
    (circuitHaar (Index σ L d))) (HasCompactSupport.of_compactSpace _)
  rw [← integral_prod _ hi,←mp_integral_comp h₁ h₃.measurable,
    ←mp_integral_comp (independent P) h₂.measurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change score E R A (state σ L d (original t)) =
    score E R A (after P E (external P t) (completed P t))
  unfold Paper.ReviewSlide.Cut.score after
  simp_rw [replacement P t he _ hr]

theorem branch_sum (he : Disjoint E P.region) (e : ↥E → Bool) (U W : Table σ L d)
    (hp : 0 < weight E e (before P E U)) :
    ∑ z, branch P E R e U W z = 1 := by
  unfold branch
  rw [←sum_div,joint_sum,after_weight P E he,div_self hp.ne']

theorem branch_nonneg (e : ↥E → Bool) (U W : Table σ L d) (z : ↥R → Bool) :
    0 ≤ branch P E R e U W z :=
  div_nonneg (sum_nonneg fun _ _ => bornProb_nonneg _ _) (weight_nonneg _ _ _)

theorem branch_trace (he : Disjoint E P.region) (hr : R ⊆ P.allowed)
    (e : ↥E → Bool) (U W : Table σ L d) (hp : 0 < weight E e (before P E U)) :
    let ρ := conditional P.region E e (before P E U)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∃ A : (↥R → Bool) → Mat (Config ↥P.region),
      (∀ z, Represents P.region (pull (gates P.indices W) R z) (A z)) ∧
      ∀ z, (branch P E R e U W z : ℂ) = (ρ * A z).trace := by
  intro ρ
  have hg : ∀ g ∈ gates P.indices W, g.1 ∈ P.region ∧ g.2.1 ∈ P.region := by
    intro g h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hh := P.endpoints k (P.index_mem.mp hk)
    exact ⟨(mem_filter.mp hh.1).1,(mem_filter.mp hh.2).1⟩
  have hout : ∀ g ∈ gates P.indices W, g.1 ∉ E ∧ g.2.1 ∉ E := fun g h =>
    ⟨disjoint_right.mp he (hg g h).1,disjoint_right.mp he (hg g h).2⟩
  have hρ := conditional_state P.region E e (before P E U) hp
  choose A hA using fun z => pull_matrix _ hg (hr.trans P.subset) z
  refine ⟨hρ.1,hρ.2,A,hA,fun z => ?_⟩
  rw [branch,after,Complex.ofReal_div,joint_pull _ (proper _ _) E e hout,
    conditional_trace P.region E e _ hp (hA z)]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

theorem branch_walsh (he : Disjoint E P.region) (hr : R ⊆ P.allowed)
    (e : ↥E → Bool) (U W : Table σ L d) (hp : 0 < weight E e (before P E U)) :
    let ρ := conditional P.region E e (before P E U)
    ∃ A : (↥R → Bool) → Mat (Config ↥P.region),
      (∀ z, Represents P.region (pull (gates P.indices W) R z) (A z)) ∧
      ∀ S, (walsh (branch P E R e U W) S : ℂ) =
        (ρ * ∑ z, (character z S : ℂ) • A z).trace := by
  intro ρ
  obtain ⟨_,_,A,hA,ht⟩ := branch_trace P E R he hr e U W hp
  refine ⟨A,hA,fun S => ?_⟩
  rw [walsh,Complex.ofReal_sum,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_mul,ht,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_comm]


end Projector

end
end Paper.ReviewSlideCyclic
