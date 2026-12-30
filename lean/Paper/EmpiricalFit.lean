import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SM S9–10 and main Figure 4. Regression and interpolation formulas

The fitted slopes use one observation per abscissa and no inverse-error
weights. The data are supplied to each formula, independently of any model
for the decay. In particular an interpolation between two measured widths
does not certify the sampler at a fractional width.
-/

set_option autoImplicit false
namespace Paper.Empirical.Fit

open Finset Real
noncomputable section

variable {I : Type*} [Fintype I]

def avg (x : I → ℝ) : ℝ := (∑ i, x i) / Fintype.card I

def centered (x : I → ℝ) (i : I) : ℝ := x i - avg x

def spread (x : I → ℝ) : ℝ := ∑ i, (centered x i)^2

def slope (x y : I → ℝ) : ℝ :=
  (∑ i, centered x i * centered y i) / spread x

def offset (x y : I → ℝ) : ℝ := avg y - slope x y * avg x

def residual (x y : I → ℝ) (i : I) : ℝ :=
  y i - (offset x y + slope x y * x i)

def loss (x y : I → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - (a + b * x i))^2

theorem sum_centered [Nonempty I] (x : I → ℝ) : ∑ i, centered x i = 0 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold centered avg
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ h,
    sub_self]

theorem spread_pos {x : I → ℝ} {i j : I} (h : x i ≠ x j) : 0 < spread x := by
  have hn : ∀ k ∈ (univ : Finset I), 0 ≤ centered x k ^ 2 := fun _ _ => sq_nonneg _
  refine (sum_nonneg hn).lt_of_ne ?_
  intro hz
  have e := (sum_eq_zero_iff_of_nonneg hn).mp hz.symm
  have hi : x i = avg x := sub_eq_zero.mp (sq_eq_zero_iff.mp (e i (mem_univ _)))
  have hj : x j = avg x := sub_eq_zero.mp (sq_eq_zero_iff.mp (e j (mem_univ _)))
  exact h (hi.trans hj.symm)

theorem residual_centered (x y : I → ℝ) (i : I) :
    residual x y i = centered y i - slope x y * centered x i := by
  unfold residual offset centered
  ring

theorem normal_equations [Nonempty I] (x y : I → ℝ) (hx : 0 < spread x) :
    (∑ i, residual x y i) = 0 ∧ (∑ i, x i * residual x y i) = 0 := by
  have h₀ : (∑ i, residual x y i) = 0 := by
    simp only [residual_centered, sum_sub_distrib, ← mul_sum, sum_centered, mul_zero,
      sub_self]
  have h₁ : (∑ i, centered x i * residual x y i) = 0 := by
    have he (i) : centered x i * residual x y i =
        centered x i * centered y i - slope x y * (centered x i)^2 := by
      rw [residual_centered]
      ring
    simp only [he, sum_sub_distrib, ← mul_sum]
    change _ - slope x y * spread x = 0
    rw [slope, div_mul_cancel₀ _ hx.ne', sub_self]
  refine ⟨h₀, ?_⟩
  simp only [centered, sub_mul, sum_sub_distrib, ← mul_sum, h₀, mul_zero, sub_zero] at h₁
  exact h₁

/-- Exact sum-of-squares decomposition at any competing line. -/
theorem loss_decomposition [Nonempty I] (x y : I → ℝ) (hx : 0 < spread x) (a b : ℝ) :
    loss x y a b = loss x y (offset x y) (slope x y) +
      ∑ i, ((offset x y - a) + (slope x y - b) * x i)^2 := by
  obtain ⟨h₀, h₁⟩ := normal_equations x y hx
  have he (i) : (y i - (a + b * x i))^2 =
      (residual x y i)^2 + ((offset x y - a) + (slope x y - b) * x i)^2 +
      (2 * (offset x y - a)) * residual x y i +
      (2 * (slope x y - b)) * (x i * residual x y i) := by
    unfold residual
    ring
  unfold loss
  simp only [he, sum_add_distrib, ← mul_sum, h₀, h₁, mul_zero, add_zero]
  rfl

theorem least_squares [Nonempty I] (x y : I → ℝ) (hx : 0 < spread x) (a b : ℝ) :
    loss x y (offset x y) (slope x y) ≤ loss x y a b := by
  rw [loss_decomposition x y hx a b]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- The minimizer is unique as soon as two abscissas differ. -/
theorem unique_fit [Nonempty I] (x y : I → ℝ) {i j : I} (hx : x i ≠ x j)
    {a b : ℝ} (h : loss x y a b ≤ loss x y (offset x y) (slope x y)) :
    a = offset x y ∧ b = slope x y := by
  rw [loss_decomposition x y (spread_pos hx) a b, add_le_iff_nonpos_right] at h
  have hn : ∀ k ∈ (univ : Finset I),
      0 ≤ ((offset x y - a) + (slope x y - b) * x k)^2 := fun _ _ => sq_nonneg _
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm h (sum_nonneg hn))
  have hi := sq_eq_zero_iff.mp (hz i (mem_univ _))
  have hj := sq_eq_zero_iff.mp (hz j (mem_univ _))
  have hb : slope x y - b = 0 := by
    refine (mul_eq_zero.mp (show (slope x y - b) * (x i - x j) = 0 by
      rw [mul_sub]
      linarith)).resolve_right (sub_ne_zero.mpr hx)
  exact ⟨by rw [hb, zero_mul, add_zero] at hi; exact (sub_eq_zero.mp hi).symm,
    (sub_eq_zero.mp hb).symm⟩

def decay (x v : I → ℝ) : ℝ := 1 - exp (slope x (fun i => log (v i)))

def exponential (x v : I → ℝ) (t : ℝ) : ℝ :=
  exp (offset x (fun i => log (v i)) + slope x (fun i => log (v i)) * t)

/-- A fit to the logarithm of the mean patch product yields the stated
per-cycle fractional decay, and is optimal for unweighted log residuals. -/
theorem log_fit [Nonempty I] (x v : I → ℝ) (hx : 0 < spread x)
    (hv : ∀ i, 0 < v i) (a b t : ℝ) :
    (∑ i, log (v i / exponential x v (x i)) ^ 2) ≤
      (∑ i, log (v i / exp (a + b * x i)) ^ 2) ∧
    1 - exponential x v (t + 1) / exponential x v t = decay x v := by
  constructor
  · simp only [exponential, fun i s => log_div (hv i).ne' (exp_pos s).ne', log_exp]
    exact least_squares x (fun i => log (v i)) hx a b
  · unfold exponential decay
    rw [← exp_sub]
    congr 2
    ring

/-- Position of a positive target between two log values. -/
def fraction (y₀ y₁ target : ℝ) : ℝ :=
  (log y₀ - log target) / (log y₀ - log y₁)

def interpolate (w₀ w₁ y₀ y₁ target : ℝ) : ℝ :=
  w₀ + (w₁ - w₀) * fraction y₀ y₁ target

/-- Exact log-linear interpolation used to infer the width in Figure 4(a). -/
theorem interpolate_spec {w₀ w₁ y₀ y₁ target : ℝ} (hw : w₀ < w₁)
    (hy : y₁ < y₀) (h₁ : 0 < y₁) (hl : y₁ ≤ target) (hu : target ≤ y₀) :
    let w := interpolate w₀ w₁ y₀ y₁ target
    w ∈ Set.Icc w₀ w₁ ∧
    exp (log y₀ + (log y₁ - log y₀) * ((w - w₀) / (w₁ - w₀))) = target := by
  intro w
  have ht := h₁.trans_le hl
  have hlog : 0 < log y₀ - log y₁ := sub_pos.mpr (log_lt_log h₁ hy)
  have hfrac : 0 ≤ fraction y₀ y₁ target :=
    div_nonneg (sub_nonneg.mpr (log_le_log ht hu)) hlog.le
  have hu' : fraction y₀ y₁ target ≤ 1 :=
    (div_le_one hlog).mpr (sub_le_sub_left (log_le_log h₁ hl) _)
  have hww := sub_pos.mpr hw
  refine ⟨⟨le_add_of_nonneg_right (mul_nonneg hww.le hfrac), ?_⟩, ?_⟩
  · unfold w interpolate
    linarith [mul_le_of_le_one_right hww.le hu']
  · have h : log y₀ + (log y₁ - log y₀) * ((w - w₀) / (w₁ - w₀)) = log target := by
      unfold w interpolate fraction
      field_simp
      ring
    rw [h, exp_log ht]

end
end Paper.Empirical.Fit
