import FinalLayer.PauliComparison

/-! The full swap-to-Pauli expansion on an arbitrary subset of a finite
set of wires, proved entry by entry from the one-qubit identity. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V]

abbrev Config (V : Type) := V → Qubit

def stringEntry (p : Word V) (x y : Config V) : ℂ :=
  ∏ i, pauli (p i) (x i) (y i)

def patched (S : Finset V) (x y : Config V) : Config V :=
  fun i => if i ∈ S then y i else x i

def exchangeSites (S : Finset V) : Equiv.Perm (Config V × Config V) where
  toFun z := (patched S z.1 z.2, patched S z.2 z.1)
  invFun z := (patched S z.1 z.2, patched S z.2 z.1)
  left_inv := by
    intro z
    ext i <;> by_cases h : i ∈ S <;> simp [patched,h]
  right_inv := by
    intro z
    ext i <;> by_cases h : i ∈ S <;> simp [patched,h]

def siteCoeff (S : Finset V) (i : V) (a : PLabel) : ℂ :=
  if a ≠ 0 → i ∈ S then (if i ∈ S then 1/2 else 1) else 0

theorem swap_coeff_product (S : Finset V) (p : Word V) :
    (swapCoeff S p : ℂ) = ∏ i, siteCoeff S i (p i) := by
  simp only [siteCoeff,Fintype.prod_ite_zero]
  rw [Finset.prod_ite,Finset.filter_mem_eq_inter,univ_inter,prod_const,prod_const_one,mul_one]
  unfold swapCoeff
  split_ifs <;> simp

omit [Fintype V] in
theorem single_exchange (S : Finset V) (i : V) (x y z w : Config V) :
    ∑ a, siteCoeff S i a * (pauli a (x i) (y i) * pauli a (z i) (w i)) =
      if y i = patched S x z i ∧ w i = patched S z x i then (1:ℂ) else 0 := by
  by_cases h : i ∈ S
  · simp only [siteCoeff,h,implies_true,↓reduceIte,patched,← Finset.mul_sum,pauli_entries]
    split_ifs <;> norm_num <;> simp_all [eq_comm,and_comm]
  simp only [siteCoeff,h,imp_false,not_not,↓reduceIte,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq',mem_univ,pauli_zero,Matrix.one_apply,patched]
  split_ifs <;> norm_num <;> simp_all [eq_comm,and_comm]

theorem swap_entries (S : Finset V) (x y z w : Config V) :
    ∑ p, (swapCoeff S p : ℂ) * (stringEntry p x y * stringEntry p z w) =
      if (y,w) = exchangeSites S (x,z) then 1 else 0 := by
  let f := fun i a => siteCoeff S i a * (pauli a (x i) (y i) * pauli a (z i) (w i))
  have he : (∑ p, (swapCoeff S p : ℂ) * (stringEntry p x y * stringEntry p z w)) =
      ∏ i, ∑ a, f i a := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro p _
    rw [swap_coeff_product]
    simp only [f,stringEntry,Finset.prod_mul_distrib]
  rw [he]
  dsimp only [f]
  simp_rw [single_exchange]
  rw [Finset.prod_boole]
  have h : (∀ i ∈ (univ : Finset V), y i = patched S x z i ∧ w i = patched S z x i) ↔
      (y,w) = exchangeSites S (x,z) := by
    simp [exchangeSites,funext_iff,forall_and]
  split_ifs <;> tauto

end
end FinalLayer
