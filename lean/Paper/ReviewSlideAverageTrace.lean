import Paper.ReviewSlideAverageLaw

/-!
# The projected density and the physical state of each nonzero branch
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
open Matrix Paper.DepthProof.Moment Paper.AllToAll
open scoped ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V]

theorem joint_sum (E : Finset V) (e : ↥E → Bool) (R : Finset V) (ψ : State V) :
    ∑ z, joint E e R z ψ = weight E e ψ := by
  simp_rw [joint_born,weight_born R,sum_filter]
  rw [sum_comm]
  change _ = ∑ x, ‖projectState E e ψ x‖ ^ 2
  rw [←Equiv.sum_comp (configBoolEquiv V)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (fun v : ↥R => x v.val) (mem_univ _)]
  · simp [bornProb]
  exact fun b _ hb => if_neg fun he => hb (funext he).symm

theorem score_uniform (E R : Finset V) (A : Finset (Finset ↥R)) (ψ : State V) :
    (∫ e, ∫ z, |Slice.project A (fun y =>
      (2:ℝ)^Fintype.card ↥E * joint E e R y ψ) z| ∂unifBool ↥R ∂unifBool ↥E) = score E R A ψ := by
  change (∫ e, Slice.mean A (fun y => (2:ℝ)^Fintype.card ↥E * joint E e R y ψ) ∂unifBool ↥E) = _
  simp_rw [Slice.mean_scale _ _ (show 0 ≤ (2:ℝ)^Fintype.card ↥E from by positivity)]
  rw [integral_const_mul,integral_unifBool]
  unfold score
  field_simp

variable {L d K r : ℕ} (P : Plan L d K r) (E R : Finset (Site L))

theorem branch_sum (he : Disjoint E P.region) (e : ↥E → Bool) (U W : Table L d)
    (hp : 0 < weight E e (before P E U)) :
    ∑ z, branch P E R e U W z = 1 := by
  unfold branch
  rw [←sum_div,joint_sum,after_weight P E he,div_self hp.ne']

theorem branch_nonneg (e : ↥E → Bool) (U W : Table L d) (z : ↥R → Bool) :
    0 ≤ branch P E R e U W z :=
  div_nonneg (sum_nonneg fun _ _ => bornProb_nonneg _ _) (weight_nonneg _ _ _)

theorem branch_trace (he : Disjoint E P.region) (hr : R ⊆ P.allowed)
    (e : ↥E → Bool) (U W : Table L d) (hp : 0 < weight E e (before P E U)) :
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
  choose A hA using fun z => pull_matrix _ hg (hr.trans P.allowed_sub) z
  refine ⟨hρ.1,hρ.2,A,hA,fun z => ?_⟩
  rw [branch,after,Complex.ofReal_div,joint_pull _ (proper _ _) E e hout,
    conditional_trace P.region E e _ hp (hA z)]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

theorem branch_walsh (he : Disjoint E P.region) (hr : R ⊆ P.allowed)
    (e : ↥E → Bool) (U W : Table L d) (hp : 0 < weight E e (before P E U)) :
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

end Cut

end
end Paper.ReviewSlide
