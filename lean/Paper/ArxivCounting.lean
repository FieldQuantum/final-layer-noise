import Paper.ReviewWholeConstants

/-!
# SM S3, bookkeeping of the joint estimate

The factor four counts local pairs of masks. The additional factor two
pays for the remaining cell projections after the square root. The loss
in the exponent is exactly a factor 25 for the residue classes and a
factor two for the square root. Both block scales use the same constants.
-/

set_option autoImplicit false
namespace Paper.ArxivJoint
open Real Filter Paper.CoarseGrid
open Paper.CycleCircuit.Local (threshold log_large)
noncomputable section

variable {K d r s t w u : ℕ} {a b : ℝ}

/-- The same cell budget is paid once after taking the square root. -/
theorem combine (hb : 0 ≤ b) (ha : a ≤ 2^u * exp (-(1/46080:ℝ)*d*r))
    (hb' : b ≤ 2^u * exp (-(1/46080:ℝ)*d*s)) (ht : r+s = t) :
    8 * √(a*b) ≤ 8 * 2^u * exp (-(1/46080:ℝ)*d*t/2) := by
  rw [mul_assoc (8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (mul_le_mul ha hb' hb (by positivity)).trans_eq ?_
  rw [mul_pow,sq (exp _),←exp_add,←ht,Nat.cast_add,mul_mul_mul_comm,←exp_add]
  rw [←sq]
  congr 2
  ring

theorem thin (d u : ℕ) (h : w ≤ 25*t) :
    8 * (2:ℝ)^u * exp (-(1/46080:ℝ)*d*t/2) ≤
    8 * 2^u * exp (-(1/46080:ℝ)*d*w/50) := by
  have he : (w:ℝ) ≤ 25*t := by exact_mod_cast h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]

theorem count_cost (d : ℕ) (hu : u ≤ 9*K^2*w) :
    4^u * (8 * 2^u * exp (-(1/46080:ℝ)*d*w/50)) ≤
    8 * exp ((9*(K:ℝ)^2*log 8 - (1/46080:ℝ)*d/50)*w) := by
  have he : (u:ℝ) ≤ 9*(K:ℝ)^2*w := by exact_mod_cast hu
  have hp : (4:ℝ)^u * 2^u = exp (u * log 8) := by
    rw [←mul_pow,exp_nat_mul,exp_log (by norm_num)]
    norm_num
  rw [show (4:ℝ)^u * (8 * 2^u * exp (-(1/46080:ℝ)*d*w/50)) =
    8 * ((4^u * 2^u) * exp (-(1/46080:ℝ)*d*w/50)) by ring,hp,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right he (log_nonneg (by norm_num : (1:ℝ) ≤ 8))]

def q (d : ℕ) := exp (-(1/4608000:ℝ)*d)

theorem absorb (h : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (w : ℕ) :
    8 * exp ((9*(K:ℝ)^2*log 8 - (1/46080:ℝ)*d/50)*w) ≤ 8 * (q d)^w := by
  unfold q
  rw [←exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) w)]

end
end Paper.ArxivJoint
