import Paper.ReviewSlideRepresentation

/-!
# Record probabilities, projected states and the normalized trace on the retained region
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
variable {V : Type} [DecidableEq V] [Fintype V]

def projector (E : Finset V) (e : ↥E → Bool) : Mat (Config V) :=
  Matrix.diagonal fun x => if ∀ v : ↥E, x v.val = boolToQubit (e v) then 1 else 0

def weight (E : Finset V) (e : ↥E → Bool) (ψ : State V) : ℝ :=
  normSqState (projectState E e ψ)

def joint (E : Finset V) (e : ↥E → Bool) (R : Finset V) (r : ↥R → Bool) (ψ : State V) : ℝ :=
  ∑ x ∈ univ.filter (fun x : V → Bool =>
    (∀ v : ↥E, x v.val = e v) ∧ (∀ v : ↥R, x v.val = r v)), bornProb ψ x

theorem project_density (E : Finset V) (e : ↥E → Bool) (ψ : State V) :
    projector E e * density ψ * projector E e = density (projectState E e ψ) := by
  ext i j
  simp only [projector,mul_diagonal,diagonal_mul,density,Matrix.of_apply,projectState]
  split_ifs <;> simp

theorem weight_trace (E : Finset V) (e : ↥E → Bool) (ψ : State V) :
    (weight E e ψ : ℂ) = (projector E e * density ψ).trace := by
  change (normSqState _ : ℂ) = _
  rw [← Paper.BasisTrace.pureDensity_trace]
  change (density (projectState E e ψ)).trace = _
  rw [← project_density,trace_mul_cycle]
  have hi : projector E e * projector E e = projector E e := by
    ext i j
    rw [projector,diagonal_mul,diagonal_apply]
    split_ifs <;> simp
  rw [hi]

theorem bit_match (x y : Bool) : boolToQubit x = boolToQubit y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem weight_born (E : Finset V) (e : ↥E → Bool) (ψ : State V) :
    weight E e ψ = ∑ x ∈ univ.filter (fun x : V → Bool =>
      ∀ v : ↥E, x v.val = e v), bornProb ψ x := by
  rw [weight,normSqState,← Equiv.sum_comp (configBoolEquiv V),sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [projectState,bornProb,configBoolEquiv,Equiv.coe_fn_mk,bit_match]
  split <;> simp

theorem joint_born (E : Finset V) (e : ↥E → Bool) (R : Finset V) (r : ↥R → Bool)
    (ψ : State V) :
    joint E e R r ψ = weight R r (projectState E e ψ) := by
  rw [weight_born,joint,sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [bornProb,projectState,configBoolEquiv,Equiv.coe_fn_mk,bit_match]
  split_ifs <;> simp_all

theorem weight_inner (R : Finset V) (r : ↥R → Bool) (ψ : State V) :
    (weight R r ψ : ℂ) = innerState ψ (projectState R r ψ) := by
  rw [weight,normSqState,innerState,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  simp only [projectState]
  split
  · rw [Complex.ofReal_pow,mul_comm,Complex.star_def,Complex.mul_conj']
  · simp

theorem joint_pull (gs : Circuit V) (hp : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (E : Finset V) (e : ↥E → Bool) (hout : ∀ g ∈ gs, g.1 ∉ E ∧ g.2.1 ∉ E)
    (R : Finset V) (r : ↥R → Bool) (ψ : State V) :
    (joint E e R r (applyGateList gs ψ) : ℂ) =
      innerState (projectState E e ψ) (pull gs R r (projectState E e ψ)) := by
  rw [joint_born,← applyGateList_projectState_comm gs hout,weight_inner,
    applyGateList_adjoint _ hp]
  rfl

def normalized (ψ : State V) : State V :=
  fun x => ((Real.sqrt (normSqState ψ) : ℂ)⁻¹) * ψ x

def conditional (H E : Finset V) (e : ↥E → Bool) (ψ : State V) :=
  reducedOn H (density (normalized (projectState E e ψ)))

theorem normalized_density (ψ : State V) (hp : 0 < normSqState ψ) :
    (normSqState ψ : ℂ) • density (normalized ψ) = density ψ := by
  have h : ((Real.sqrt (normSqState ψ)) : ℂ)^2 = (normSqState ψ : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le]
  have hn : (Real.sqrt (normSqState ψ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  ext i j
  simp only [density,Matrix.smul_apply,Matrix.of_apply,normalized,smul_eq_mul,StarMul.star_mul,
    star_inv₀,Complex.star_def,Complex.conj_ofReal]
  conv_lhs => lhs; rw [← h]
  field_simp
  ring

theorem conditional_scale (H E : Finset V) (e : ↥E → Bool)
    (ψ : State V) (hp : 0 < weight E e ψ) :
    (weight E e ψ : ℂ) • conditional H E e ψ =
      reducedOn H (projector E e * density ψ * projector E e) := by
  rw [project_density,← normalized_density (projectState E e ψ) hp]
  ext i j
  simp only [conditional,weight,reducedOn,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]

theorem conditional_state (H E : Finset V) (e : ↥E → Bool)
    (ψ : State V) (hp : 0 < weight E e ψ) :
    (conditional H E e ψ).PosSemidef ∧ (conditional H E e ψ).trace = 1 := by
  refine ⟨Basis.reduced_pos H (Basis.density_pos _),?_⟩
  have h := congrArg Matrix.trace (conditional_scale H E e ψ hp)
  rw [trace_smul,smul_eq_mul,Basis.reduced_trace,project_density] at h
  have ht : (density (projectState E e ψ)).trace = (weight E e ψ : ℂ) :=
    Paper.BasisTrace.pureDensity_trace _
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') (h.trans (by rw [ht,mul_one]))

theorem conditional_trace (H E : Finset V) (e : ↥E → Bool) (ψ : State V)
    (hp : 0 < weight E e ψ) {F : State V → State V} {A : Mat (Config ↥H)}
    (hF : Represents H F A) :
    innerState (projectState E e ψ) (F (projectState E e ψ)) =
      (weight E e ψ : ℂ) * (conditional H E e ψ * A).trace := by
  rw [trace_mul_comm,← smul_eq_mul,← trace_smul,← Matrix.mul_smul,
    conditional_scale H E e ψ hp,project_density,contraction hF]

end Cut

end
end Paper.ReviewSlide
