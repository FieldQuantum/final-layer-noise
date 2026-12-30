import Paper.EmpiricalSuffix
import Mathlib.Data.Matrix.Notation

/-!
# SM S10. Printed summaries of the connected Clifford tests

A half-error count of one across an entire ensemble forces exactly one
nonzero realization. This inference uses the integer-valued stabilizer
calculation, not a normal approximation or a fitted curve. All input
counts here are reproduced by the independent Exp4a / Exp5a replay.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Samples
open Finset Paper.Empirical.Binary

theorem one {I : Type} [Fintype I] (f : I → ℕ) (h : ∑ i, f i = 1) :
    ∃! i, 0 < f i := by
  classical
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by omega)
  refine ⟨i,by omega,fun j hj => ?_⟩
  by_contra hn
  have hh : (∑ k ∈ ({j,i} : Finset I), f k) ≤ (∑ k, f k) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair hn] at hh
  omega

/-- All zero at k=16 and one positive summand at k=8 follow from the
empirical means and the integer-valued rank test. -/
theorem rare (eight sixteen : Fin 1024 → ℕ)
    (h8 : (∑ i, (eight i:ℝ)/2) / 1024 = 0.00048828125)
    (h16 : (∑ i, (sixteen i:ℝ)/2) / 1024 = 0) :
    (∃! i, 0 < eight i) ∧ ∀ i, sixteen i = 0 := by
  rw [← sum_div,← Nat.cast_sum] at h8 h16
  have h₈ : ∑ i, eight i = 1 := by
    exact_mod_cast (show (↑(∑ i, eight i) : ℝ) = 1 by linarith)
  have h₁₆ : ∑ i, sixteen i = 0 := by
    exact_mod_cast (show (↑(∑ i, sixteen i) : ℝ) = 0 by linarith)
  exact ⟨one _ h₈,fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    h₁₆ i (mem_univ i)⟩

theorem headline :
    |(761 : ℚ) / 2048 - 0.372| < 0.0005 ∧
    |(70 : ℚ) / 2048 - 0.0342| < 0.00005 ∧
    (1 : ℚ) / 2048 = 0.00048828125 := by
  decide +kernel

/-- Each row records side length, trials, total half errors at k=4,
and total half errors under Bernoulli replacement with mean log n. -/
structure Row where
  side : ℕ
  trials : ℕ
  fixed : ℕ
  bern : ℕ

def study : Fin 8 → Row :=
  ![⟨16,2048,112,111⟩,⟨20,2048,118,107⟩,⟨24,2048,134,69⟩,
    ⟨28,2048,129,79⟩,⟨32,2048,123,72⟩,⟨40,1024,55,27⟩,⟨48,1024,61,22⟩,
    ⟨64,512,32,6⟩]

def avg (i : Fin 8) (f : Row → ℕ) : ℚ :=
  (f (study i):ℚ) / (2 * (study i).trials)

theorem sizes :
    (∀ i, avg 5 Row.fixed ≤ avg i Row.fixed ∧ avg i Row.fixed ≤ avg 2 Row.fixed) ∧
    |avg 5 Row.fixed - 0.0269| < 0.00005 ∧ |avg 2 Row.fixed - 0.0327| < 0.00005 ∧
    (study 0).side^2 = 256 ∧ (study 7).side^2 = 4096 ∧
    |avg 0 Row.bern - 0.0271| < 0.00005 ∧ |avg 7 Row.bern - 0.0059| < 0.00005 ∧
    avg 2 Row.bern < avg 3 Row.bern := by
  decide +kernel

end Paper.ReviewIterate.Samples
