import Paper.EmpiricalDevice

/-!
# SM S9. Exact updates of a patch state vector

The statements give the four scalar assignments of each two-wire block
and the two assignments of each one-wire block. They apply to every state,
including states entangled across all wires.
-/

set_option autoImplicit false
namespace Paper.Empirical.Device

open FinalLayer Paper.Circuit
noncomputable section

variable {V : Type} [DecidableEq V]

theorem single_update (i : V) (U : Gate Qubit) (ψ : State V) (x : Config V) :
    let v := fun a => ψ (Function.update x i a)
    let y := fun a => applySingle i U ψ (Function.update x i a)
    y 0 = U.val 0 0 * v 0 + U.val 0 1 * v 1 ∧
    y 1 = U.val 1 0 * v 0 + U.val 1 1 * v 1 := by
  simp [applySingle,Fin.sum_univ_two]

def pair (e : V × V) (x : Config V) (a b : Qubit) :=
  Function.update (Function.update x e.2 b) e.1 a

theorem pair_first (e : V × V) (x : Config V) (a b : Qubit) :
    pair e x a b e.1 = a := Function.update_self _ _ _

theorem pair_second {e : V × V} (he : e.1 ≠ e.2) (x : Config V) (a b : Qubit) :
    pair e x a b e.2 = b := by simp [pair,he.symm]

theorem pair_pair (e : V × V) (x : Config V) (a b c d : Qubit) :
    pair e (pair e x a b) c d = pair e x c d := by
  funext i
  by_cases h : i = e.1
  · rw [h,pair_first,pair_first]
  by_cases k : i = e.2
  · subst i
    simp [pair,h]
  · simp [pair,h,k]

theorem pair_self (e : V × V) (x : Config V) : pair e x (x e.1) (x e.2) = x := by
  simp [pair]

theorem pair_update {e : V × V} (he : e.1 ≠ e.2) (U : Gate Qubit)
    (t : ℝ) (ψ : State V) (x : Config V) :
    let v := fun a b => ψ (pair e x a b)
    let y := fun a b => applyGate e (lift U t) ψ (pair e x a b)
    y 0 0 = v 0 0 ∧
    y 0 1 = U.val 0 0 * v 0 1 + U.val 0 1 * v 1 0 ∧
    y 1 0 = U.val 1 0 * v 0 1 + U.val 1 1 * v 1 0 ∧
    y 1 1 = phase t * v 1 1 := by
  have apply (a b : Qubit) :
      applyGate e (lift U t) ψ (pair e x a b) =
        ∑ ij : EdgeSpace, sectorLift U.val t (a,b) ij * ψ (pair e x ij.1 ij.2) := by
    unfold applyGate
    rw [pair_first,pair_second he]
    exact Finset.sum_congr rfl fun ij _ =>
      congrArg ((sectorLift U.val t (a,b) ij) * ·)
        (congrArg ψ (pair_pair e x a b ij.1 ij.2))
  simp [apply,Fintype.sum_prod_type,Fin.sum_univ_two,sectorLift]

theorem fsim_update {e : V × V} (he : e.1 ≠ e.2) (θ φ p m o : ℝ)
    (ψ : State V) (x : Config V) :
    let v := fun a b => ψ (pair e x a b)
    let y := fun a b => applyGate e (fSim θ φ p m o) ψ (pair e x a b)
    y 0 0 = v 0 0 ∧
    y 0 1 = phase (p+m) * Real.cos θ * v 0 1 +
      phase (p-o) * (-Complex.I * Real.sin θ) * v 1 0 ∧
    y 1 0 = phase (p+o) * (-Complex.I * Real.sin θ) * v 0 1 +
      phase (p-m) * Real.cos θ * v 1 0 ∧
    y 1 1 = phase (2*p-φ) * v 1 1 :=
  pair_update he (block (Real.cos θ) (Real.sin θ) p m o
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ)) _ ψ x

end
end Paper.Empirical.Device
