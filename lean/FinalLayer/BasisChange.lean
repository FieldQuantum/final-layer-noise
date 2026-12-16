import FinalLayer.EdgeCoefficients
import FinalLayer.Transfer

/-! An exact intertwining on any finite register, including all idle
wires. This is an equality of individual coefficients, before evaluation
on an input state. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V]

def clearEdge (e : V × V) (S : Finset V) := (S.erase e.1).erase e.2

def fillEdge (e : V × V) (S : Finset V) := insert e.1 (insert e.2 S)

def moveSwap (e : V × V) (f : Finset V → ℝ) (S : Finset V) :=
  if e.1 ∈ S ↔ e.2 ∈ S then f S else 2/5 * (f (clearEdge e S) + f (fillEdge e S))

theorem moveSwap_grid (e : Edge) (f : TestFn) (S : Labels) :
    moveSwap e f S = gateStep e f S := rfl

theorem kernel_symm (p q : PairLabel) : pairKernel p q = pairKernel q p := by
  unfold pairKernel
  split_ifs <;> rfl

omit [DecidableEq V] in
theorem layer_symm (E : Matching V) (p q : Word V) :
    layerKernel E p q = layerKernel E q p := by
  unfold layerKernel
  have h : (∀ x, idleWire E x → p x = q x) ↔ ∀ x, idleWire E x → q x = p x :=
    ⟨fun ha x hx => (ha x hx).symm,fun ha x hx => (ha x hx).symm⟩
  split_ifs <;> first | rfl | exact prod_congr rfl (fun _ _ => kernel_symm _ _) | tauto

variable [Fintype V]

theorem residual_clear (S : Finset V) (e : V × V) (q : Word V) :
    restMass (clearEdge e S) e q = restMass S e q := by
  apply prod_congr rfl
  intro x hx
  obtain ⟨h₂,hx⟩ := mem_erase.mp hx
  obtain ⟨h₁,_⟩ := mem_erase.mp hx
  simp [color,clearEdge,h₁,h₂]

theorem residual_fill (S : Finset V) (e : V × V) (q : Word V) :
    restMass (fillEdge e S) e q = restMass S e q := by
  apply prod_congr rfl
  intro x hx
  obtain ⟨h₂,hx⟩ := mem_erase.mp hx
  obtain ⟨h₁,_⟩ := mem_erase.mp hx
  simp [color,fillEdge,h₁,h₂]

theorem local_action (S : Finset V) (e : V × V) (he : e.1 ≠ e.2) (q : Word V) :
    restMass S e q * edgeAction (color S e.1) (color S e.2)
        (fun a b => twoMass a b (readPair q e)) =
      moveSwap e (fun B => swapCoeff B q) S := by
  simp only [moveSwap,split_mass _ e he q,residual_clear,residual_fill]
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;>
    simp [edgeAction,color,h₁,h₂,clearEdge,fillEdge] <;> ring

theorem intertwine (S : Finset V) (e : V × V) (he : e.1 ≠ e.2) (q : Word V) :
    (∑ p, swapCoeff S p * layerKernel {e} p q) =
      moveSwap e (fun B => swapCoeff B q) S := by
  have h : (∑ p, swapCoeff S p * layerKernel {e} p q) =
      ∑ p, layerKernel {e} q p * swapCoeff S p := by
    apply sum_congr rfl
    intro p _
    rw [layer_symm,mul_comm]
  rw [h,lift_pair_kernel q e he,← local_action S e he,← transfer_edge,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [split_mass S e he,read_write q e he,residual_write,kernel_symm]
  ring

end
end FinalLayer
