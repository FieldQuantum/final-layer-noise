import Paper.RouteSwapTensorGates

/-!
# Purification with one common ensemble label

The amplitude on branch j is multiplied by the square root of its
probability. The extra label is left untouched by the gates and signs.
Tracing it out gives the original density, so the mixture is taken before
the square.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset Matrix FinalLayer Paper.Circuit Paper.ShellCut Paper.CircuitDisintegration
open Paper.DepthProof.Conditional
open scoped Classical ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d) (ρ : Ensemble L)

def amplify (φ : Fin ρ.n → State (Site L)) (x : Config C.Wire) (a : Fin ρ.n × C.Aux) :=
  (Real.sqrt (ρ.p a.1) : ℂ) * vector C (φ a.1) x a.2

def density : Mat (Register C.Wire C.Aux) :=
  ∑ j, (ρ.p j : ℂ) • jointDensity (vector C (ρ.ψ j))

theorem amplify_norm :
    (∑ x, ∑ a, ‖amplify C ρ ρ.ψ x a‖ ^ 2) = 1 := by
  simp only [Fintype.sum_prod_type,amplify,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (ρ.nonneg _)]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,vector_norm,ρ.unit,mul_one]
  exact ρ.prob

private theorem amplitude_pair (j : Fin ρ.n) (x y : ℂ) :
    star ((Real.sqrt (ρ.p j) : ℂ) * x) * ((Real.sqrt (ρ.p j) : ℂ) * y) =
    (ρ.p j : ℂ) * (star x * y) := by
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
  conv_rhs => rw [← Real.sq_sqrt (ρ.nonneg j),Complex.ofReal_pow]
  ring

theorem density_pos : (density C ρ).PosSemidef := by
  let A : Matrix (Register C.Wire C.Aux) (Fin ρ.n) ℂ :=
    of fun x j => amplify C ρ ρ.ψ x.1 (j,x.2)
  have he : density C ρ = A * Aᴴ := by
    ext x y
    rw [density,Matrix.sum_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply,smul_eq_mul,jointDensity,of_apply,conjTranspose_apply,A,amplify]
    conv_rhs => rw [mul_comm,amplitude_pair,mul_comm (star _)]
  rw [he]
  exact posSemidef_self_mul_conjTranspose A

theorem density_trace : (density C ρ).trace = 1 := by
  have h j := jointDensity_trace _ ((vector_norm C (ρ.ψ j)).trans (ρ.unit j))
  simp only [density,trace_sum,trace_smul,h,smul_eq_mul,mul_one,← Complex.ofReal_sum,
    ρ.prob,Complex.ofReal_one]

theorem amplify_form (φ : Fin ρ.n → State (Site L)) (z : C.Aux → ℝ) (q : Word C.Wire) :
    form (reduced (amplify C ρ φ) (fun b => z b.2)) q =
    ∑ j, (ρ.p j : ℂ) * form (reduced (vector C (φ j)) z) q := by
  have he (x y : Config C.Wire) :
      reduced (amplify C ρ φ) (fun b => z b.2) x y =
        ∑ j, (ρ.p j : ℂ) * reduced (vector C (φ j)) z x y := by
    simp only [reduced,of_apply,Fintype.sum_prod_type,amplify,amplitude_pair,
      Finset.mul_sum,mul_assoc]
  simp only [form,he,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem amplify_trace (z : C.Aux → ℝ) (q : Word C.Wire) :
    form (reduced (amplify C ρ ρ.ψ) (fun b => z b.2)) q =
      (density C ρ * jointPauli q z).trace := by
  rw [amplify_form]
  simp only [density,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    smul_eq_mul,jointDensity_pauli]

theorem gates_amplify (U : Table C) :
    applyPrefixAux C.activeList C.activeList.length le_rfl U (amplify C ρ ρ.ψ) =
    amplify C ρ (fun j => Paper.DepthProof.Conditional.evolve C (draw C U) (ρ.ψ j)) := by
  funext x a
  change applyGateList (gateTable C U) (fun y =>
    (Real.sqrt (ρ.p a.1) : ℂ) * vector C (ρ.ψ a.1) y a.2) x = _
  rw [applyGateList_smul,gateTable_vector]
  rfl

end
end Paper.RouteSwapTensor.Transport
