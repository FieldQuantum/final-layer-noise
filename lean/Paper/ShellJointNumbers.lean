import Paper.DepthNumbers
import Paper.ShellJointDefs

/-! Exact logarithmic budget for all branches in SM S11's two-copy estimate. -/
set_option autoImplicit false
namespace Paper.ShellJoint
open Real
noncomputable section

/-- The certified exponent before weakening it to 50. -/
def exponent : ℝ := 5361/100

def total (x : ℝ) (w : ℕ) := 8 * exp (-exponent*x)^w

def missBudget (x : ℝ) (w : ℕ) := total x w / 15^w

def branchBudget (x : ℝ) (w : ℕ) := missBudget x w / 6000^(4*w)

theorem missBudget_nonneg (x : ℝ) (w : ℕ) : 0 ≤ missBudget x w := by
  unfold missBudget total
  positivity

theorem branchBudget_nonneg (x : ℝ) (w : ℕ) : 0 ≤ branchBudget x w := by
  unfold branchBudget
  exact div_nonneg (missBudget_nonneg x w) (by positivity)

theorem first_count {m w : ℕ} (x : ℝ) (hm : m ≤ 4*w) :
    6000^m * branchBudget x w ≤ missBudget x w := by
  unfold branchBudget
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6000) hm)
    (branchBudget_nonneg x w)).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem neighbor_count (x : ℝ) (w : ℕ) : 15^w * missBudget x w = total x w :=
  mul_div_cancel₀ _ (by positivity)

private theorem logs {x u h w : ℝ} (hx : 1 ≤ x) (hw : 0 ≤ w)
    (hu : u ≤ 5*w) (hh : 6000*w ≤ h) :
    h*log 2 + x/16*(4400*u-15*h) + 4*w*log 6000 + w*log 15 ≤ w*(-exponent*x) := by
  have hlog : 0 ≤ h*log 2 + 4*w*log 6000 + w*log 15 := by
    have hpos : 0 ≤ h := le_trans (by positivity) hh
    exact add_nonneg (add_nonneg (mul_nonneg hpos (log_nonneg (by norm_num)))
      (mul_nonneg (by positivity) (log_nonneg (by norm_num))))
      (mul_nonneg hw (log_nonneg (by norm_num)))
  have h2 : 0 ≤ 15/16 - log 2 := by linarith only [Real.log_two_lt_d9]
  have hb : h*log 2 + (4400*u-15*h)/16 + 4*w*log 6000 + w*log 15 ≤ -exponent*w := by
    unfold exponent
    linarith only [hu, mul_le_mul_of_nonneg_left hh h2,
      mul_le_mul_of_nonneg_right Paper.DepthNumbers.joint_exponent.le hw]
  linarith only [le_mul_of_one_le_left hlog hx,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ x by linarith only [hx])]

private theorem pow_log (a : ℝ) (ha : 0 < a) (n : ℕ) :
    a^n = exp ((n:ℝ)*log a) := by rw [exp_nat_mul, exp_log ha]

/-- The bound is uniform in the actual numbers h of required shell hits and
u of prescribed active or inactive centers. This uniformity is used before
any sum over the choices of first misses or neighbors. -/
theorem branch_cost {x : ℝ} {u h w : ℕ} (hx : 1 ≤ x)
    (hu : u ≤ 5*w) (hh : 6000*w ≤ h) :
    2^h * (8 * exp (x/16 * (4400*(u:ℝ) - 15*(h:ℝ)))) ≤ branchBudget x w := by
  have hl := logs (u := u) (h := h) (w := w) hx (Nat.cast_nonneg _)
    (by exact_mod_cast hu) (by exact_mod_cast hh)
  unfold branchBudget missBudget total
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), pow_log 2 (by norm_num),
    pow_log 6000 (by norm_num), pow_log 15 (by norm_num), ← exp_nat_mul]
  push_cast
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl)
    (by norm_num : (0:ℝ) ≤ 8))
  rw [exp_add, exp_add, exp_add]
  ring

end
end Paper.ShellJoint
