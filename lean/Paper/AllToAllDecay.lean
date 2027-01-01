import Paper.AllToAllHistory
import Paper.AllToAllConstants

/-! # The intermediate collision bounds of S8

This file records the two terms before the complementary cuts are paired,
the finite geometric series in the log-mass recurrence, and the exceptional
mass of the two cuts with no crossings. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset Real
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V]

theorem crossing_ceiling (heven : Even (Fintype.card V)) (H : Finset V) :
    let k := min H.card Hᶜ.card
    layerFactor H ≤ (9/10:ℝ)^⌈(k:ℝ)/2⌉₊ ∧ (9/10:ℝ)^⌈(k:ℝ)/2⌉₊ ≤ crossBase^k := by
  intro k
  rw [reveal_count]
  refine ⟨layer_multiplier heven H,?_⟩
  have hb : crossBase^2 = 9/10 := sq_sqrt (by norm_num)
  rw [← hb,← pow_mul]
  exact pow_le_pow_of_le_one crossBase_pos.le crossBase_bounds.2.le (by omega)

theorem mass_cut_bounds (heven : Even (Fintype.card V)) (d : ℕ) :
    Z V (d+1) ≤ ∑ H : Finset V, weights d H * crossBase^(min H.card Hᶜ.card) ∧
    (∑ H : Finset V, weights d H * crossBase^(min H.card Hᶜ.card)) ≤
      ∑ H : Finset V, weights d H * (crossBase^H.card + crossBase^Hᶜ.card) ∧
    (∑ H : Finset V, weights d H * (crossBase^H.card + crossBase^Hᶜ.card)) =
      2 * ∑ H : Finset V, weights d H * crossBase^H.card := by
  rw [Z_succ]
  refine ⟨sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
    (layerFactor_exact heven H) (weights_nonneg _ _),?_,?_⟩
  · refine sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ (weights_nonneg _ _)
    obtain h|h := min_choice H.card Hᶜ.card
    · rw [h]
      exact le_add_of_nonneg_right (pow_nonneg crossBase_pos.le _)
    rw [h]
    exact le_add_of_nonneg_left (pow_nonneg crossBase_pos.le _)
  have hh : (∑ H : Finset V, weights d H * crossBase^Hᶜ.card) =
      ∑ H : Finset V, weights d H * crossBase^H.card := by
    rw [← sum_compl (fun H => weights d H * crossBase^H.card)]
    simp_rw [weights_compl]
  simp only [mul_add,sum_add_distrib,hh,two_mul]

theorem log_mass_iterate (heven : Even (Fintype.card V)) (d : ℕ) :
    log (Z V d) ≤ (1-crossExponent)^d * log (Z V 0) +
      log 2 * ∑ j ∈ range d, (1-crossExponent)^j := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (log_mass_step heven d).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr crossExponent_bounds.2.le)) le_rfl).trans_eq ?_
    rw [sum_range_succ',pow_zero]
    simp only [pow_succ,← sum_mul]
    ring

theorem geometric_cross_bound (d : ℕ) :
    (∑ j ∈ range d, (1-crossExponent)^j) ≤ 1/crossExponent := by
  rw [le_div_iff₀ crossExponent_bounds.1]
  have hn := pow_nonneg (sub_nonneg.mpr crossExponent_bounds.2.le) d
  linarith [geom_sum_mul (1-crossExponent) d]

def exceptional (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) : ℝ :=
  weights d (∅ : Finset V) + weights d (univ : Finset V)

theorem exceptional_le (heven : Even (Fintype.card V)) (d : ℕ) :
    exceptional V d ≤ 2 := by
  have hu : weights d (univ : Finset V) = weights d (∅ : Finset V) := by
    simpa using weights_compl d (∅ : Finset V)
  rw [exceptional,hu]
  linarith [weights_empty_le heven d]

theorem empty_cuts (heven : Even (Fintype.card V)) :
    layerFactor (∅ : Finset V) = 1 ∧ layerFactor (univ : Finset V) = 1 := by
  letI := layer_nonempty heven
  simp [layerFactor,multiplier,edgeFactor,avg_const]

theorem other_cuts (heven : Even (Fintype.card V)) {H : Finset V}
    (h₁ : H ≠ ∅) (h₂ : H ≠ univ) : layerFactor H ≤ 9/10 := by
  simpa [h₁,h₂] using factor_polish heven H

theorem exceptional_step (heven : Even (Fintype.card V)) (d : ℕ) :
    Z V (d+1) ≤ exceptional V d + 9/10 * (Z V d - exceptional V d) ∧
    exceptional V d + 9/10 * (Z V d - exceptional V d) ≤ 9/10 * Z V d + 2/10 := by
  constructor
  · have h := sum_le_sum (s := univ) fun H _ =>
      mul_le_mul_of_nonneg_left (factor_polish heven H) (weights_nonneg d H)
    simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_mul, Fintype.sum_ite_eq',
      ← Z_succ] at h
    change Z V (d+1) ≤ Z V d * (9 / 10) + _ + _ at h
    unfold exceptional
    linarith
  linarith [exceptional_le heven d]

end
end Paper.AllToAll
