import Paper.AllToAllInput
import Mathlib.LinearAlgebra.Trace

/-!
# The normalized symmetric projection for one fresh qubit
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Pauli
open Finset MeasureTheory FinalLayer Matrix Paper.AllToAll Paper.HaarMeasure
open scoped Kronecker Classical
noncomputable section

namespace Symmetric
abbrev D := Config Unit
abbrev Pair := TwoStrings Unit

def space : Submodule ℂ (Pair → ℂ) where
  carrier := {x | ∀ i, x i.swap = x i}
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply,hx i,hy i]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro c x hx i
    simp only [Pi.smul_apply,hx i]

def projection : Mat Pair := (1/2:ℂ) • (1+copySwap D)

theorem apply (x : Pair → ℂ) (i : Pair) :
    Matrix.toLin' projection x i = (x i + x i.swap)/2 := by
  have he (j : Pair) : i = j.swap ↔ i.swap = j := by
    constructor
    · intro h; rw [h,Prod.swap_swap]
    · intro h; rw [← h,Prod.swap_swap]
  simp only [Matrix.toLin'_apply,projection,mulVec,dotProduct,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,Matrix.one_apply,copySwap,Matrix.of_apply,he,mul_add,
    add_mul,sum_add_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  ring

theorem orthogonal : star projection = projection := by
  ext i j
  have he : j = i.swap ↔ i = j.swap := by
    constructor <;> intro h <;> rw [h,Prod.swap_swap]
  simp [projection,Matrix.star_apply,copySwap,Matrix.one_apply,he,eq_comm (a := j) (b := i)]
  have h₂ : (starRingEnd ℂ) (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  split_ifs <;> norm_num [h₂]

theorem is_projection : LinearMap.IsProj space (Matrix.toLin' projection) := by
  constructor
  · intro x i
    rw [apply,apply,Prod.swap_swap,add_comm]
  intro x hx
  funext i
  rw [apply,show x i.swap = x i from hx i]
  ring

theorem projection_trace : projection.trace = 3 := by
  have hs : (copySwap D).trace = 2 := by
    rw [Matrix.trace,Fintype.sum_prod_type]
    have he (x y : D) : (x,y) = (x,y).swap ↔ x = y := by
      constructor
      · exact fun h => congrArg Prod.fst h
      · intro h; subst y; rfl
    simp only [diag_apply,copySwap,Matrix.of_apply,he,sum_ite_eq,mem_univ,if_true]
    simp [D,Config,Qubit,Fintype.card_fun]
  rw [projection,trace_smul,trace_add,hs,trace_one,smul_eq_mul]
  norm_num [Pair,TwoStrings,Config,Qubit,Fintype.card_fun]

theorem dimension : Module.finrank ℂ space = 3 := by
  have h := is_projection.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Pair),
    LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin',projection_trace] at h
  exact_mod_cast h.symm

def input : Mat Pair := Matrix.of fun u v =>
  ∫ W, tensorEntry (density (productInput W)) u v ∂inputHaar Unit

theorem input_eq : input = (1/3:ℂ) • projection := by
  ext i j
  rw [input,Matrix.of_apply,input_single,projection,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.add_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem input_trace : input.trace = 1 := by
  rw [input_eq,trace_smul,projection_trace,smul_eq_mul]
  norm_num

end Symmetric

end
end Paper.ReviewSlide.Pauli
