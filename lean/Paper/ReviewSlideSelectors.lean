import Paper.ReviewSlideLocal
import Paper.CycleCircuitWalshSigns

/-!
# Literal cell averaging, complementary filters and character orthogonality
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

namespace Selectors
variable {I : Type} [DecidableEq I] [Fintype I]

def average (A : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) :=
  ∫ y, f (fun i => if i ∈ A then y i else x i) ∂unifBool I

theorem diagonal (A S : Finset I) (x : I → Bool) :
    average A (fun y => character y S) x = if Disjoint A S then character x S else 0 := by
  rw [average,integral_unifBool]
  by_cases h : Disjoint A S
  · have hfix (y : I → Bool) :
        character (fun i => if i ∈ A then y i else x i) S = character x S := by
      exact prod_congr rfl fun i hi => by simp [disjoint_left.mp h.symm hi]
    simp only [if_pos h,hfix,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp h
  let f := fun y : I → Bool => character (fun j => if j ∈ A then y j else x j) S
  have hflip (y : I → Bool) : invertBit (invertBit y i) i = y := by simp [invertBit]
  let e : Equiv.Perm (I → Bool) := ⟨fun y => invertBit y i,fun y => invertBit y i,hflip,hflip⟩
  have he (y : I → Bool) : f (e y) = -f y := by
    have ht : (fun j => if j ∈ A then e y j else x j) =
        invertBit (fun j => if j ∈ A then y j else x j) i := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [e,invertBit,hi]
      simp [e,invertBit,Function.update_of_ne hj]
    unfold f
    rw [ht,character_flip,walshSign,if_pos hs]
    exact mul_neg_one _
  have ht := Equiv.sum_comp e f
  simp only [he,sum_neg_distrib] at ht
  rw [if_neg h,show (∑ y, f y) = 0 by linarith,mul_zero]

theorem complement (A S : Finset I) (x : I → Bool) :
    character x S - average A (fun y => character y S) x =
      if Disjoint A S then 0 else character x S := by
  rw [diagonal]
  split_ifs <;> simp

theorem dominates (A : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) :
    |average A f x| ≤ average A (fun y => |f y|) x := by
  rw [average,average,integral_unifBool,integral_unifBool,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 1/(2:ℝ)^Fintype.card I)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

omit [DecidableEq I] [Fintype I] in
theorem commuting {Ω : Type} (m : Ω → Finset I → ℝ) (a b : Finset I → ℝ) :
    scaleCoeff (scaleCoeff m a) b = scaleCoeff (scaleCoeff m b) a := by
  funext u S
  unfold scaleCoeff
  ring

theorem ortho (S T : Finset I) :
    (∫ y, character y S * character y T ∂unifBool I) = if S = T then 1 else 0 := by
  let D := (S \ T) ∪ (T \ S)
  have he (y : I → Bool) : character y S * character y T = character y D := by
    have hr := Paper.CycleCircuit.WalshCost.character_product y S T
    rw [hr]
    congr 1
    ext i
    simp only [D,mem_union,mem_inter,mem_sdiff]
    tauto
  have h := diagonal univ D (fun _ => false)
  have hd : Disjoint univ D ↔ S = T := by
    constructor
    · intro hu
      ext i
      have hn := disjoint_left.mp hu (mem_univ i)
      simp only [D,mem_union,mem_sdiff] at hn
      tauto
    rintro rfl
    simp [D]
  simp only [average,mem_univ,if_true,hd] at h
  simp_rw [he]
  rw [h]
  simp [character,signBit]

end Selectors

end
end Paper.ReviewSlide
