import Paper.BasisTrace
import Paper.EmpiricalGeneratorLocal

/-!
# Computational samples do not determine another product-basis law

Even with identity channels, the full computational-basis probability
mass function can be identical for two normalized inputs whose outcomes
are deterministic and distinct after a fixed local rotation.
-/

set_option autoImplicit false
namespace Paper.BasisTrace
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem identity_law (V : I → Gate Qubit) (ψ : State I) :
    law (fun _ => unitaryChannel 1) V ψ = bornProb (applyAllSingles V ψ) := by
  have he : noisyState (fun _ : I => unitaryChannel 1) (pureDensity ψ) = pureDensity ψ := by
    have hk (r : I → Fin 1) :
        jointKraus (fun _ => unitaryChannel 1) r = 1 := by
      refine Eq.trans ?_ tensor_one
      refine congrArg tensor (funext fun i => ?_)
      change (![ (1 : Mat Qubit)] : Fin 1 → Mat Qubit) (r i) = 1
      rw [Subsingleton.elim (r i) (0:Fin 1)]
      rfl
    unfold noisyState
    change (∑ r : I → Fin 1, _) = _
    rw [Fintype.sum_unique,hk,star_one,Matrix.one_mul,Matrix.mul_one]
  funext x
  dsimp only [law]
  rw [he,rotation_pureDensity]
  simp [pureDensity,bornProb,Complex.star_def,Complex.mul_conj',←Complex.ofReal_pow]

def dualColumn (V : I → Gate Qubit) (b : Config I) : State I :=
  fun a => star (rotation V) a b

theorem dualColumn_apply (V : I → Gate Qubit) (b a : Config I) :
    applyAllSingles V (dualColumn V b) a = if a = b then 1 else 0 := by
  rw [applyAllSingles_apply]
  change (rotation V * star (rotation V)) a b = _
  rw [unitary.mul_star_self_of_mem (rotation_unitary V),Matrix.one_apply]

theorem dualColumn_point (V : I → Gate Qubit) (b x : I → Bool) :
    law (fun _ => unitaryChannel 1) V (dualColumn V (configBoolEquiv I b)) x =
      if x = b then 1 else 0 := by
  rw [identity_law,bornProb,dualColumn_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split <;> simp

theorem dualColumn_normalized (V : I → Gate Qubit) (b : I → Bool) :
    normSqState (dualColumn V (configBoolEquiv I b)) = 1 := by
  rw [← law_sum (fun _ => unitaryChannel 1) V]
  simp [dualColumn_point]

/-- Two rows of this rotation differ only in sign at each entry. -/
theorem uniform_row (a b c : Qubit) :
    ‖Empirical.Binary.Generator.H.val a c‖ = ‖Empirical.Binary.Generator.H.val b c‖ := by
  let F := Real.sqrt (1/2) • (!![(1:ℂ),1;1,-1] : Mat Qubit)
  have h : Empirical.Binary.Generator.H.val = F := by
    change Real.sqrt (1/2) • (pauli 1 + pauli 3) = _
    refine congrArg (fun A : Mat Qubit => Real.sqrt (1/2) • A) ?_
    change !![(0:ℂ),1;1,0] + !![(1:ℂ),0;0,-1] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [F,norm_smul]

theorem dualColumn_same (b c : Config I) :
    let F : I → Gate Qubit := fun _ => Empirical.Binary.Generator.H
    law (fun _ => unitaryChannel 1) (fun _ => 1) (dualColumn F b) =
      law (fun _ => unitaryChannel 1) (fun _ => 1) (dualColumn F c) := by
  intro F
  have hi (ψ : State I) : applyAllSingles (fun _ => 1) ψ = ψ := by
    funext a
    rw [applyAllSingles_apply]
    change (tensor (fun _ : I => (1 : Mat Qubit)) *ᵥ ψ) a = ψ a
    rw [tensor_one,Matrix.one_mulVec]
  rw [identity_law,identity_law,hi,hi]
  funext x
  simp only [bornProb,dualColumn,Matrix.star_apply,norm_star,rotation,tensor,of_apply,
    norm_prod]
  exact congrArg (fun t : ℝ => t^2)
    (prod_congr rfl (fun i _ => uniform_row (b i) (c i) _))

/-- Even a nonlinear map of the entire probability law would be
insufficient. The witness states depend on no postprocessor. -/
theorem no_postprocessing (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    let F : I → Gate Qubit := fun _ => Empirical.Binary.Generator.H
    ¬ ∃ P : ((I → Bool) → ℝ) → (I → Bool) → ℝ, ∀ ψ : State I, normSqState ψ = 1 →
      P (law (fun _ => unitaryChannel 1) (fun _ => 1) ψ) =
        law (fun _ => unitaryChannel 1) F ψ := by
  intro F
  rintro ⟨P,hP⟩
  let z : I → Bool := fun _ => false
  let w : I → Bool := fun _ => true
  have hne : z ≠ w := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact fun h => Bool.false_ne_true (congrFun h i)
  have hh := congrArg P (dualColumn_same (configBoolEquiv I z) (configBoolEquiv I w))
  rw [hP _ (dualColumn_normalized F z),hP _ (dualColumn_normalized F w)] at hh
  have hc := congrFun hh z
  rw [dualColumn_point,dualColumn_point,if_pos rfl,if_neg hne] at hc
  exact one_ne_zero hc

end
end Paper.BasisTrace
