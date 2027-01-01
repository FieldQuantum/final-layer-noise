import Paper.ReviewIterateMix
import Paper.EmpiricalScores
import Mathlib.MeasureTheory.Group.Integral

/-!
# Figure 3. The ideal Haar reference for linear XEB

For an entire Haar unitary of dimension N the mean ideal score is
1 − 2/(N+1) for every positive batch size. This gives one precise meaning
of "sufficiently random" in the caption. No identification of the
experimental circuits with a Haar unitary is assumed.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.XEB

open Finset FinalLayer MeasureTheory Paper.HaarMeasure Paper.Empirical Paper.ObservableMean
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] (k : D)

def law (U : Gate D) (i : D) := ‖U.val i k‖^2

theorem normalized (U : Gate D) : ∑ i, law k U i = 1 := by
  have hdiag : (star U.val * U.val) k k = 1 := by
    rw [unitary.coe_star_mul_self]
    simp
  rw [Matrix.mul_apply] at hdiag
  have h := congrArg Complex.re hdiag
  have he (i : D) : (star (U.val i k) * U.val i k).re = law k U i := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
    rfl
  simpa only [Complex.re_sum,Matrix.star_apply,he,Complex.one_re] using h

theorem continuous_law (i : D) : Continuous (fun U => law k U i) := by
  exact (((continuous_apply k).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous (fun U : Gate D => U.val)))).norm).pow _

def second (i j : D) := ∫ U, law k U i * law k U j ∂gateHaar D

private theorem integrable_mul (i j : D) :
    Integrable (fun U => law k U i * law k U j) (gateHaar D) :=
  continuous_integrable_gateHaar ((continuous_law k i).mul (continuous_law k j))

private def value (i j : D) (U : Gate D) := law k U i ^ 2 + law k U j ^ 2

private theorem continuous_value (i j : D) : Continuous (value k i j) :=
  ((continuous_law k i).pow _).add ((continuous_law k j).pow _)

private theorem rotation_sum {i j : D} (h : i ≠ j) (U : Gate D) :
    value k i j (rotate h false * U) + value k i j (rotate h true * U) =
      value k i j U + 4 * (law k U i * law k U j) := by
  have htop (b : Bool) : (rotate h b * U).val i k =
      c * (U.val i k + phase b * U.val j k) := mix_top _ _ _ _ _
  have hbot (b : Bool) : (rotate h b * U).val j k =
      c * (U.val i k - phase b * U.val j k) := mix_bottom h _ _ _
  simp only [value,law,htop,hbot,phase,if_true,Bool.false_eq_true,if_false,one_mul]
  exact two_bases _ _

theorem distinct {i j : D} (h : i ≠ j) : second k i i + second k j j = 4 * second k i j := by
  have he := congrArg (fun f : Gate D → ℝ => ∫ U, f U ∂gateHaar D)
    (funext (rotation_sum k h))
  have hr (b : Bool) : Integrable (fun U => value k i j (rotate h b * U)) (gateHaar D) :=
    continuous_integrable_gateHaar ((continuous_value k i j).comp (continuous_const.mul continuous_id))
  dsimp only at he
  rw [integral_add (hr false) (hr true),
    integral_add (continuous_integrable_gateHaar (continuous_value k i j))
      ((integrable_mul k i j).const_mul _),
    integral_const_mul,integral_mul_left_eq_self (value k i j),
    integral_mul_left_eq_self (value k i j)] at he
  have heq : (∫ U, value k i j U ∂gateHaar D) = 4 * second k i j :=
    add_left_cancel he
  simpa only [value,pow_two,integral_add (integrable_mul k i i) (integrable_mul k j j),second]
    using heq

theorem all_pairs (i j : D) :
    4 * second k i j = second k i i + second k j j + if i = j then 2*second k i i else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    ring
  rw [if_neg h,add_zero,distinct k h]

theorem total_second : ∑ i, ∑ j, second k i j = 1 := by
  have e (i : D) : ∑ j, second k i j = ∫ U, law k U i ∂gateHaar D := by
    unfold second
    rw [← integral_finset_sum _ (fun j _ => integrable_mul k i j)]
    simp only [← mul_sum,normalized,mul_one]
  simp_rw [e]
  rw [← integral_finset_sum _ (fun i _ => continuous_integrable_gateHaar (continuous_law k i))]
  simp [normalized]

theorem collision : (∫ U, ∑ i, law k U i ^ 2 ∂gateHaar D) = 2 / (Fintype.card D + 1 : ℝ) := by
  have h := congrArg (fun y : ℝ => 4*y) (total_second k)
  simp only [mul_sum,all_pairs,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,nsmul_eq_mul] at h
  simp only [← mul_sum] at h
  simp only [pow_two]
  rw [integral_finset_sum _ (fun i _ => integrable_mul k i i)]
  change (∑ i, second k i i) = _
  rw [eq_div_iff (by positivity : (Fintype.card D + 1 : ℝ) ≠ 0)]
  linarith

theorem ideal (n M : ℕ) (hN : Fintype.card D = 2^n) (hM : 0 < M) :
    (∫ U, mean (iid (law k U)) (fun xs : Fin M → D => xeb n (law k U) xs) ∂gateHaar D) =
      1 - 2 / ((2 : ℝ)^n + 1) := by
  simp_rw [fun U => xeb_ideal n (normalized k U) hM]
  have hi : Integrable (fun U => ∑ i, law k U i ^ 2) (gateHaar D) :=
    continuous_integrable_gateHaar (continuous_finset_sum _ fun i _ => (continuous_law k i).pow _)
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,collision,hN]
  simp
  field_simp
  ring

end
end Paper.ReviewIterate.XEB
