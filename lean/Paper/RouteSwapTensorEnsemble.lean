import Paper.RouteSwapTensorExact

/-!
# Every density matrix on the cut is realized by a physical ensemble

The states in the spectral resolution are reindexed to the original
lattice before evaluation of the retained circuit.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset Matrix FinalLayer Paper.Circuit Paper.ShellCut Paper.LightCone
open Paper.DepthProof.Conditional
open scoped Classical ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)

/-- Spectral resolution on the cut, reindexed to normalized states on the
whole lattice. The auxiliary component is included in the eigenvectors. -/
theorem resolve {ρ : Mat (Register C.Wire C.Aux)} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ (p : Register C.Wire C.Aux → ℝ) (ψ : Register C.Wire C.Aux → State (Site L)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, normSqState (ψ i) = 1) ∧
      ρ = ∑ i, (p i : ℂ) • jointDensity (vector C (ψ i)) := by
  let U := hρ.1.eigenvectorUnitary
  let p := hρ.1.eigenvalues
  let Λ := diagonal (fun i => (p i : ℂ))
  have hd : ρ = U.val * Λ * star U.val := hρ.1.spectral_theorem
  let e := splitConfig C.touched
  let ψ := fun i x => U.val (e x) i
  refine ⟨p,ψ,fun i => hρ.eigenvalues_nonneg i,?_,?_,?_⟩
  · rw [hd,trace_mul_cycle,unitary.coe_star_mul_self,one_mul] at ht
    simpa only [Λ,trace_diagonal,Complex.re_sum,Complex.ofReal_re,Complex.one_re]
      using congrArg Complex.re ht
  · intro i
    change (∑ x, ‖U.val (e x) i‖ ^ 2) = 1
    rw [Equiv.sum_comp e (fun x => ‖U.val x i‖ ^ 2)]
    have hi := congrFun (congrFun (unitary.coe_star_mul_self U) i) i
    simpa [Matrix.mul_apply,Matrix.star_apply,Complex.conj_mul',← Complex.ofReal_pow]
      using congrArg Complex.re hi
  · have hv (i x a) : vector C (ψ i) x a = U.val (x,a) i := by
      change U.val (e (e.symm (x,a))) i = _
      rw [Equiv.apply_symm_apply]
    rw [hd]
    ext u v
    rw [Matrix.mul_apply]
    simp only [Λ,Matrix.mul_diagonal,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.star_apply,jointDensity,Matrix.of_apply,hv]
    exact sum_congr rfl fun i _ => by ring

theorem density_onto {D : Mat (Register C.Wire C.Aux)} (hD : D.PosSemidef) (ht : D.trace = 1) :
    ∃ ρ : Ensemble L, density C ρ = D := by
  obtain ⟨p,ψ,hp,hs,hn,he⟩ := resolve C hD ht
  let e := (Fintype.equivFin (Register C.Wire C.Aux)).symm
  let ρ : Ensemble L := {
    n := Fintype.card (Register C.Wire C.Aux)
    p := fun i => p (e i)
    ψ := fun i => ψ (e i)
    nonneg := fun i => hp (e i)
    prob := (Equiv.sum_comp e p).trans hs
    unit := fun i => hn (e i)
  }
  exact ⟨ρ,(Equiv.sum_comp e (fun j => (p j : ℂ) • jointDensity (vector C (ψ j)))).trans he.symm⟩

end
end Paper.RouteSwapTensor.Transport
