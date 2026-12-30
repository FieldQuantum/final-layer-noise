import Paper.ReviewSlideAverage

/-!
# The Born mixture over a common exterior record and independent gates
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


namespace Cut
variable {V : Type} [Fintype V] [DecidableEq V]

theorem weight_nonneg (E : Finset V) (e : ↥E → Bool) (ψ : State V) : 0 ≤ weight E e ψ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem weight_sum (E : Finset V) (ψ : State V) (h : normSqState ψ = 1) :
    ∑ e, weight E e ψ = 1 := by
  simp_rw [weight_born,sum_filter]
  rw [sum_comm,←bornProb_sum ψ h]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (fun v : ↥E => x v.val) (mem_univ _)]
  · simp
  exact fun b _ hb => if_neg fun he => hb (funext he).symm

theorem joint_le (E : Finset V) (e : ↥E → Bool) (R : Finset V) (z : ↥R → Bool)
    (ψ : State V) : joint E e R z ψ ≤ weight E e ψ := by
  rw [joint,weight_born]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => bornProb_nonneg _ _
  intro x h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩

def score (E R : Finset V) (A : Finset (Finset ↥R)) (ψ : State V) :=
  ∑ e : ↥E → Bool, Slice.mean A (fun z => joint E e R z ψ)

variable {Ω : Type} [TopologicalSpace Ω] {ψ : Ω → State V}

theorem continuous_joint (E : Finset V) (e : ↥E → Bool) (R : Finset V) (z : ↥R → Bool)
    (hp : ∀ x, Continuous (fun u => ψ u x)) :
    Continuous (fun u => joint E e R z (ψ u)) :=
  continuous_finset_sum _ fun x _ => (hp (configBoolEquiv V x)).norm.pow 2

theorem continuous_score (E R : Finset V) (A : Finset (Finset ↥R))
    (hp : ∀ x, Continuous (fun u => ψ u x)) :
    Continuous (fun u => score E R A (ψ u)) :=
  continuous_finset_sum _ fun e _ =>
    Slice.continuous_mean A (fun z => continuous_joint E e R z hp)

variable {L d K r : ℕ}

theorem continuous_gates (ks : List (Location L d)) {U : Ω → Table L d}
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

variable (P : Plan L d K r) (E : Finset (Site L))

def after (U W : Table L d) :=
  applyGateList (gates P.indices W) (before P E U)

theorem continuous_after :
    ∀ x, Continuous (fun t : Table L d × Table L d => after P E t.1 t.2 x) :=
  continuous_gates P.indices continuous_snd
    (continuous_gates (preceding P E) continuous_fst (fun _ => continuous_const))

theorem after_weight (he : Disjoint E P.region) (e : ↥E → Bool) (U W : Table L d) :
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

def branch (e : ↥E → Bool) (U W : Table L d) (z : ↥R → Bool) :=
  joint E e R z (after P E U W) / weight E e (before P E U)

theorem factor (he : Disjoint E P.region) (e : ↥E → Bool) (U W : Table L d) :
    (fun z => joint E e R z (after P E U W)) =
    (fun z => weight E e (before P E U) * branch P E R e U W z) := by
  funext z
  unfold branch
  by_cases hw : weight E e (before P E U) = 0
  · rw [hw,zero_mul]
    exact le_antisymm ((joint_le _ _ _ _ _).trans_eq ((after_weight P E he e U W).trans hw))
      (sum_nonneg fun _ _ => bornProb_nonneg _ _)
  exact (mul_div_cancel₀ _ hw).symm

theorem branch_continuous (e : ↥E → Bool) (U : Table L d) (z : ↥R → Bool) :
    Continuous (fun W => branch P E R e U W z) :=
  ((continuous_joint E e R z (continuous_after P E)).comp
    (continuous_const.prodMk continuous_id)).div_const _

variable (A : Finset (Finset ↥R))

theorem resampled (he : Disjoint E P.region) (hr : R ⊆ P.allowed) :
    (∫ U, score E R A (circuitState L d U) ∂circuitHaar (Location L d)) =
    ∫ U, ∫ W, score E R A (after P E U W) ∂circuitHaar (Location L d)
      ∂circuitHaar (Location L d) := by
  have h₁ := (mp_fst_prob (circuitHaar (Location L d))
    (circuitHaar (Location L d))).comp (original_draws L d)
  have h₂ := continuous_score E R A (continuous_after P E)
  have h₃ := continuous_score E R A (continuous_circuitState L d)
  have hi := h₂.integrable_of_hasCompactSupport (μ := (circuitHaar (Location L d)).prod
    (circuitHaar (Location L d))) (HasCompactSupport.of_compactSpace _)
  rw [← integral_prod _ hi,←mp_integral_comp h₁ h₃.measurable,
    ←mp_integral_comp (independent P) h₂.measurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change score E R A (circuitState L d (original t)) =
    score E R A (after P E (external P t) (completed P t))
  unfold score after
  simp_rw [replacement P t he _ hr]

end Cut

end
end Paper.ReviewSlide
