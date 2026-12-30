import Paper.ShellJointStopProfile

/-!
# Exact arithmetic for the ten stopping intervals

Rational Taylor polynomials bound exp from below, hence the logarithmic
increments from above. The linear contributions use the actual scaled
first interval, including its moving lower endpoint.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real Finset
noncomputable section

private def lowerExp (r : ℚ) : ℚ := ∑ i ∈ range 13, r^i / Nat.factorial i

private theorem log_interval (a b q : ℚ) (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q)
    (ht : b/a ≤ lowerExp q) : log (b:ℝ) - log (a:ℝ) ≤ (q:ℝ) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hq' : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  rw [← log_div hb'.ne' ha'.ne',log_le_iff_le_exp (by positivity)]
  have hr := (Rat.cast_le (K := ℝ)).mpr ht
  unfold lowerExp at hr
  push_cast at hr
  exact hr.trans (sum_le_exp_of_nonneg hq' 13)

private theorem log₁ : log 18000 - log 10000 ≤ 587787 / 1000000 := by
  have h := log_interval 10000 18000 (587787/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₂ : log 30000 - log 18000 ≤ 510826 / 1000000 := by
  have h := log_interval 18000 30000 (510826/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₃ : log 50000 - log 30000 ≤ 510826 / 1000000 := by
  have h := log_interval 30000 50000 (510826/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₄ : log 100000 - log 50000 ≤ 693148 / 1000000 := by
  have h := log_interval 50000 100000 (693148/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₅ : log 250000 - log 100000 ≤ 916291 / 1000000 := by
  have h := log_interval 100000 250000 (916291/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₆ : log 1000000 - log 250000 ≤ 1386295 / 1000000 := by
  have h := log_interval 250000 1000000 (1386295/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₇ : log 4000000 - log 1000000 ≤ 1386295 / 1000000 := by
  have h := log_interval 1000000 4000000 (1386295/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₈ : log 20000000 - log 4000000 ≤ 1609438 / 1000000 := by
  have h := log_interval 4000000 20000000 (1609438/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₉ : log 100000000 - log 20000000 ≤ 1609438 / 1000000 := by
  have h := log_interval 20000000 100000000 (1609438/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log₁₀ : log 487872000 - log 100000000 ≤ 1584883 / 1000000 := by
  have h := log_interval 100000000 487872000 (1584883/1000000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

def linear : ℝ :=
  200/32 * (18000 - 10000) +
  200/49 * (30000 - 18000) +
  200/86 * (50000 - 30000) +
  200/129 * (100000 - 50000) +
  200/170 * (250000 - 100000) +
  200/210 * (1000000 - 250000) +
  200/256 * (4000000 - 1000000) +
  100/315 * (20000000 - 4000000) +
  100/364 * (100000000 - 20000000) +
  100/420 * (487872000 - 100000000)

def logarithmic : ℝ :=
  200/32 * (log 18000 - log 10000) +
  200/49 * (log 30000 - log 18000) +
  200/86 * (log 50000 - log 30000) +
  200/129 * (log 100000 - log 50000) +
  200/170 * (log 250000 - log 100000) +
  200/210 * (log 1000000 - log 250000) +
  200/256 * (log 4000000 - log 1000000) +
  100/315 * (log 20000000 - log 4000000) +
  100/364 * (log 100000000 - log 20000000) +
  100/420 * (log 487872000 - log 100000000)

theorem linear_lower : 50000000 ≤ linear := by norm_num [linear]

theorem interval_budget : logarithmic + linear / (2*1317^2) < 48252/1000 := by
  unfold linear logarithmic
  linarith only [log₁,log₂,log₃,log₄,log₅,log₆,log₇,log₈,log₉,log₁₀]

end
end Paper.ShellJoint.Stopping
