import Paper.ObservableMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite-sample estimates in SM S11

A finite version of the one-sided Hoeffding inequality for the same
product weights and averages used by the Clifford replay. It suffices to
bound a random variable below the reported score. This distinction allows
the retained TV to take values in [0, 1] even when the score exceeds one.
-/
set_option autoImplicit false

namespace Paper.ReleaseClifford

open Finset Real Paper.ObservableMean
open scoped Classical
noncomputable section

/-- The chord bound for the exponential has the Bernoulli moment generating
function on the right. Its log has second derivative at most 1/4. -/
private theorem bernoulli_exp {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ≤ 0) :
    1 - p + p * exp t ≤ exp (p * t + t^2 / 8) := by
  let z (x : ℝ) := 1 - p + p * exp x
  have hz (x : ℝ) : 0 < z x := by
    rcases hp.1.eq_or_lt with h | h
    · simp [z, ← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos h (exp_pos _))
  have dz (x : ℝ) : HasDerivAt z (p * exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
  let w (x : ℝ) := p * exp x / z x
  have dw (x : ℝ) : HasDerivAt w (w x * (1 - w x)) x := by
    convert ((Real.hasDerivAt_exp x).const_mul p).div (dz x) (hz x).ne' using 1
    dsimp only [w]
    field_simp [(hz x).ne']
    ring
  let g (x : ℝ) := log (z x) - p * x - x^2 / 8
  let s (x : ℝ) := w x - p - x / 4
  have dg (x : ℝ) : HasDerivAt g (s x) x := by
    convert (((dz x).log (hz x).ne').sub ((hasDerivAt_id' x).const_mul p)).sub
      (((hasDerivAt_id' x).pow 2).div_const 8) using 1
    norm_num [s, w]
    ring
  have ds (x : ℝ) : HasDerivAt s (w x * (1 - w x) - 1 / 4) x :=
    ((dw x).sub_const p).sub ((hasDerivAt_id' x).div_const 4)
  have hs : Antitone s := by
    apply antitone_of_hasDerivAt_nonpos ds
    intro x
    change w x * (1 - w x) - 1 / 4 ≤ 0
    nlinarith [sq_nonneg (w x - 1/2)]
  have hs0 : s 0 = 0 := by simp [s, w, z]
  have hg : MonotoneOn g (Set.Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
      (fun x _ => (dg x).continuousAt.continuousWithinAt)
      (fun x _ => (dg x).hasDerivWithinAt) (fun x hx => ?_)
    have hx' : x ∈ Set.Iic (0 : ℝ) := interior_subset hx
    exact hs0.ge.trans (hs hx')
  have h := hg ht (Set.right_mem_Iic) ht
  have hg0 : g 0 = 0 := by simp [g, z]
  rw [hg0] at h
  apply (Real.log_le_iff_le_exp (hz t)).mp
  change log (z t) - p * t - t^2 / 8 ≤ 0 at h
  linarith

variable {X : Type*} [Fintype X] {q f : X → ℝ} {m : ℕ}

/-- Probability of a finite event with mass function q. -/
def chance (q : X → ℝ) (A : X → Prop) : ℝ := ∑ x, if A x then q x else 0

private theorem moment_bound (hn : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ≤ 0) :
    (∑ x, q x * exp (t * f x)) ≤ exp (mean q f * t + t^2 / 8) := by
  have hμ : mean q f ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg fun x _ => mul_nonneg (hn x) (hf x).1, ?_⟩
    exact (sum_le_sum fun x _ => mul_le_of_le_one_right (hn x) (hf x).2).trans hs.le
  calc
    _ ≤ ∑ x, q x * (1 - f x + f x * exp t) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hn x)
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
        (sub_nonneg.mpr (hf x).2) (hf x).1 (by ring)
      simpa only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, mul_comm t] using h
    _ = 1 - mean q f + mean q f * exp t := by
      simp only [mean, mul_add, mul_sub, mul_one, ← mul_assoc, sum_add_distrib,
        sum_sub_distrib, ← sum_mul, hs]
    _ ≤ _ := bernoulli_exp hμ ht

private theorem iid_moment (q f : X → ℝ) (t : ℝ) (m : ℕ) :
    (∑ xs : Fin m → X, iid q xs * exp (t * ∑ i, f (xs i))) =
      (∑ x, q x * exp (t * f x))^m := by
  rw [Fintype.sum_pow]
  simp only [iid, mul_sum, exp_sum, prod_mul_distrib]

/-- One-sided finite Hoeffding bound. A witnesses underestimation of
the mean of f by at least ε on a batch of m independent observations. -/
theorem lower_tail (hn : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε)
    (A : (Fin m → X) → Prop) (hA : ∀ xs, A xs → empirical f xs + ε ≤ mean q f) :
    chance (iid q) A ≤ exp (-2 * m * ε^2) := by
  let t := -4 * ε
  have ht : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) hε
  let b := t * ((mean q f - ε) * m)
  apply le_of_mul_le_mul_right _ (exp_pos b)
  calc
    _ = ∑ xs, (if A xs then iid q xs else 0) * exp b := sum_mul _ _ _
    _ ≤ ∑ xs : Fin m → X, iid q xs * exp (t * ∑ i, f (xs i)) := by
      refine sum_le_sum fun xs _ => ?_
      split_ifs with h
      · apply mul_le_mul_of_nonneg_left _ (iid_nonneg hn xs)
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ ht
        exact (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp
          (le_sub_iff_add_le.mpr (hA xs h))
      · rw [zero_mul]
        exact mul_nonneg (iid_nonneg hn xs) (exp_pos _).le
    _ = (∑ x, q x * exp (t * f x))^m := iid_moment q f t m
    _ ≤ exp (mean q f * t + t^2 / 8)^m :=
      pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hn x) (exp_pos _).le)
        (moment_bound hn hs hf ht) _
    _ = exp (-2 * m * ε^2) * exp b := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      dsimp only [b, t]
      ring

/-- A batch of nonnegative scores has average zero precisely when all
scores vanish. Independence gives the exact probability, even for a rare event. -/
theorem chance_zero (q : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hm : 0 < m) :
    chance (iid q) (fun xs : Fin m → X => empirical f xs = 0) =
      (chance q (fun x => f x = 0))^m := by
  unfold chance
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun xs _ => ?_
  have he : empirical f xs = 0 ↔ ∀ i, f (xs i) = 0 := by
    rw [empirical, div_eq_zero_iff, or_iff_left (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0),
      sum_eq_zero_iff_of_nonneg (fun i _ => hf (xs i))]
    simp only [mem_univ, forall_true_left]
  by_cases h : ∀ i, f (xs i) = 0
  · rw [if_pos (he.mpr h)]
    exact prod_congr rfl fun i _ => (if_pos (h i)).symm
  · rw [if_neg (he.not.mpr h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

/-- The union bound requires only common nonnegative weights, so that
estimates at different rates may be coupled. -/
theorem cover {J : Type*} [Fintype J] (hn : ∀ x, 0 ≤ q x) (A : X → Prop) (B : J → X → Prop)
    (hA : ∀ x, A x → ∃ j, B j x) : chance q A ≤ ∑ j, chance q (B j) := by
  unfold chance
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h (j : J) (_ : j ∈ univ) : 0 ≤ if B j x then q x else 0 := ite_nonneg (hn x) le_rfl
  split_ifs with hx
  · obtain ⟨j,hj⟩ := hA x hx
    exact (if_pos hj).symm.le.trans (single_le_sum h (mem_univ j))
  · exact sum_nonneg h

/-- Both tails around a score's own expectation. Here the score range
does matter. In S11 the half-count lies in [0, L²/2]. -/
theorem two_sided (hn : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1) {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) r) (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    chance (iid q) (fun xs : Fin m → X => ε ≤ |empirical f xs - mean q f|) ≤
      2 * exp (-2 * m * (ε / r)^2) := by
  let g (x : X) := f x / r
  have hg (x : X) : g x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hf x).1 hr.le, (div_le_one hr).mpr (hf x).2⟩
  have hg' (x : X) : 1 - g x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hg x).2, sub_le_self _ (hg x).1⟩
  have hμ : mean q g = mean q f / r := by simp only [mean,g,mul_div_assoc',sum_div]
  have hμ' : mean q (fun x => 1 - g x) = 1 - mean q f / r := by
    rw [← hμ]
    simp only [mean,mul_sub,mul_one,sum_sub_distrib,hs]
  have hE (xs : Fin m → X) : empirical g xs = empirical f xs / r := by
    simp only [empirical,g,← sum_div]
    exact div_right_comm _ _ _
  have hE' (xs : Fin m → X) : empirical (fun x => 1 - g x) xs = 1 - empirical f xs / r := by
    rw [← hE]
    simp [empirical,sum_sub_distrib,sub_div,hm.ne']
  let A (xs : Fin m → X) := ε ≤ |empirical f xs - mean q f|
  let B (b : Bool) (xs : Fin m → X) :=
    if b then empirical f xs + ε ≤ mean q f else mean q f + ε ≤ empirical f xs
  have hA (xs) (hx : A xs) : ∃ b, B b xs := by
    rcases le_abs.mp hx with h | h
    · exact ⟨false,show mean q f + ε ≤ empirical f xs by linarith⟩
    · exact ⟨true,show empirical f xs + ε ≤ mean q f by linarith⟩
  have h := cover (iid_nonneg hn) A B hA
  rw [Fintype.sum_bool] at h
  refine h.trans ((add_le_add ?_ ?_).trans_eq (two_mul _).symm)
  · apply lower_tail hn hs hg hm (div_nonneg hε hr.le)
    intro xs hx
    rw [hE,hμ,← add_div]
    exact div_le_div_of_nonneg_right hx hr.le
  · apply lower_tail hn hs hg' hm (div_nonneg hε hr.le)
    intro xs hx
    rw [hE',hμ']
    have hdiv := div_le_div_of_nonneg_right (show mean q f + ε ≤ empirical f xs from hx) hr.le
    rw [add_div] at hdiv
    linarith only [hdiv]

end
end Paper.ReleaseClifford
