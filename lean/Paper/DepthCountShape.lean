import Paper.DepthCountNumerics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shape series in the transfer from shell defects to the sampler (SM S11)

The power series identity follows by writing (n+1)² as a linear
combination of two binomial coefficients. The explicit small-activity
test is valid for all depth scales x ≥ 1.
-/
set_option autoImplicit false

namespace Paper.DepthCount

noncomputable def z₀ (x : ℝ) : ℝ := Real.sqrt (2*Real.exp (-50*x))
noncomputable def y₀ (x : ℝ) : ℝ := 64*Real.sqrt (z₀ x)

theorem activity_bounds {x : ℝ} (hx : 1 ≤ x) :
    64*z₀ x < 1/2 ∧ y₀ x < 284/1000000 ∧ 3/1000 < |Real.log (z₀ x)|/12 := by
  have he : Real.exp (-50*x) < 193 / 10^24 := by
    have h := exp_neg_lt_cert (x := 50) (q := 193/10^24) (by decide +kernel)
    push_cast at h
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith only [hx])) h
  have hz : z₀ x ^ 2 = 2 * Real.exp (-50*x) :=
    Real.sq_sqrt (by positivity)
  have hy : y₀ x ^ 2 = 64^2*z₀ x := by
    rw [y₀,mul_pow,Real.sq_sqrt]
    exact Real.sqrt_nonneg _
  have hy' : y₀ x < 284/1000000 := by
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,hy,mul_pow,hz]
    linarith only [he]
  have hu := pow_lt_pow_left₀ hy' (by unfold y₀; positivity) (by decide : (2:ℕ) ≠ 0)
  have hl : Real.log (z₀ x) = (Real.log 2-50*x)/2 := by
    rw [z₀,Real.log_sqrt (by positivity),Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  exact ⟨by linarith only [hu,hy],hy',
    by linarith only [neg_le_abs (Real.log (z₀ x)),hl,hx,Real.log_two_lt_d9]⟩

theorem square_series {y : ℝ} (hy : 0 ≤ y) (hy₁ : y < 1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)^2*y^(n+1)) (y*(1+y)/(1-y)^3) := by
  have hu : ‖y‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hy]
  have h₂ := hasSum_choose_mul_geometric_of_norm_lt_one 2 hu
  have h₁ := hasSum_choose_mul_geometric_of_norm_lt_one 1 hu
  have h := ((h₂.mul_left 2).sub h₁).mul_left y
  convert h using 1
  · funext n
    rw [Nat.cast_choose_two,Nat.choose_one_right,pow_succ]
    push_cast
    ring
  · have hne := (sub_pos.mpr hy₁).ne'
    norm_num
    field_simp
    ring

theorem shape_series {y : ℝ} (hy : 0 ≤ y) (hy₁ : y < 1) :
    (∑' n : ℕ, (2*((n:ℝ)+1)+1)^2 * y^(n+1)) ≤ 9*y*(1+y)/(1-y)^3 := by
  have h := (square_series hy hy₁).mul_left 9
  have he (n : ℕ) : (2*((n:ℝ)+1)+1)^2 * y^(n+1) ≤ 9 * (((n:ℝ)+1)^2*y^(n+1)) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy _)
    nlinarith only [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
  have hs := Summable.of_nonneg_of_le (fun n => by positivity) he h.summable
  refine (hs.tsum_le_tsum he h.summable).trans_eq ?_
  rw [h.tsum_eq]
  ring

theorem small_series {x : ℝ} (hx : 1 ≤ x) :
    (∑' n : ℕ, (2*((n:ℝ)+1)+1)^2 * y₀ x^(n+1)) ≤ 9*y₀ x*(1+y₀ x)/(1-y₀ x)^3 ∧
    9*y₀ x*(1+y₀ x)/(1-y₀ x)^3 < 3/1000 ∧ 3/1000 < |Real.log (z₀ x)|/12 := by
  obtain ⟨_,hy,hz⟩ := activity_bounds hx
  have hp : 0 ≤ y₀ x := by unfold y₀; positivity
  refine ⟨shape_series hp (by linarith only [hy]),?_,hz⟩
  calc
    _ ≤ (9:ℝ)*(284/1000000)*(1+284/1000000)/(1-284/1000000)^3 := by
      apply div_le_div₀ (by norm_num)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hy.le (by norm_num))
          (add_le_add_left hy.le _) (by positivity) (by norm_num)
      · norm_num
      · exact pow_le_pow_left₀ (by norm_num) (sub_le_sub_left hy.le _) 3
    _ < _ := by norm_num

end Paper.DepthCount
