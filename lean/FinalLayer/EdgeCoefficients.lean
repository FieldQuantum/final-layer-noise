import FinalLayer.ManySwap
import FinalLayer.GatePass

/-! Intertwining of the two transfer kernels on the Pauli labels of
one edge. All four configurations are included. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


def siteMass (on : Bool) (a : PLabel) : ℝ :=
  if on then 1/2 else if a = 0 then 1 else 0

def twoMass (u v : Bool) (p : PairLabel) : ℝ := siteMass u p.1 * siteMass v p.2

def edgeAction (u v : Bool) (f : Bool → Bool → ℝ) : ℝ :=
  if u = v then f u v else 2/5 * (f false false + f true true)

theorem read_kernel (a b x y : PLabel) :
    pairKernel (a,b) (x,y) = if a = 0 ∧ b = 0 then
      (if x = 0 ∧ y = 0 then 1 else 0)
    else if x = 0 ∧ y = 0 then 0 else 1/15 := by
  simp only [pairKernel,Prod.mk.injEq]

set_option maxHeartbeats 1600000 in
theorem transfer_edge (u v : Bool) (q : PairLabel) :
    ∑ p, twoMass u v p * pairKernel p q =
      edgeAction u v (fun a b => twoMass a b q) := by
  obtain ⟨x,y⟩ := q
  rw [Fintype.sum_prod_type]
  simp only [twoMass,read_kernel,Fin.sum_univ_four]
  have h₂ : (2 : PLabel) ≠ 0 := by decide
  have h₃ : (3 : PLabel) ≠ 0 := by decide
  cases u <;> cases v <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    norm_num [siteMass,edgeAction,hx,hy,h₂,h₃]

variable {V : Type} [DecidableEq V]

def color (S : Finset V) (x : V) : Bool := decide (x ∈ S)

theorem edge_mass_complex (S : Finset V) (x : V) (a : PLabel) :
    (siteMass (color S x) a : ℂ) = siteCoeff S x a := by
  by_cases h : x ∈ S <;> by_cases ha : a = 0 <;> simp [siteMass,siteCoeff,color,h,ha]

variable [Fintype V]

theorem swap_mass_prod (S : Finset V) (p : Word V) :
    swapCoeff S p = ∏ x, siteMass (color S x) (p x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,swap_coeff_product]
  simp only [edge_mass_complex]

def restMass (S : Finset V) (e : V × V) (q : Word V) :=
  ∏ x ∈ (univ.erase e.1).erase e.2, siteMass (color S x) (q x)

theorem split_mass (S : Finset V) (e : V × V) (he : e.1 ≠ e.2) (p : Word V) :
    swapCoeff S p = restMass S e p *
      twoMass (color S e.1) (color S e.2) (readPair p e) := by
  rw [swap_mass_prod,← mul_prod_erase _ _ (mem_univ e.1),← mul_prod_erase _ _
    (mem_erase.mpr ⟨he.symm,mem_univ e.2⟩)]
  unfold restMass twoMass readPair
  rw [mul_comm (∏ x ∈ _, _),mul_assoc]

theorem residual_write (S : Finset V) (e : V × V) (q : Word V) (a : PairLabel) :
    restMass S e (writePair q e a) = restMass S e q := by
  apply prod_congr rfl
  intro x hx
  obtain ⟨h₂,hx⟩ := mem_erase.mp hx
  obtain ⟨h₁,_⟩ := mem_erase.mp hx
  rw [writePair,if_neg h₁,if_neg h₂]

end
end FinalLayer
