import Paper.EmpiricalFit

/-!
# Rational bounds for an unweighted real log-linear fit

This is a small certificate checker for the fits in Figures 3 and S10.
Let `x` be the integer abscissas and `y` the positive integer numerators of
a vector of means with a common denominator `c`. Suppose `a` is the negative
slope of the fitted log means. A certificate `Cert x y lo hi base` checks
the interval from `lo / base` to `hi / base` for `exp a` by two integer
comparisons. To construct one, estimate `base * exp a` and round down and
up for `lo` and `hi`. For vectors on a small `Fin` the proof can use
`decide +kernel`. The estimates used to search for a certificate can be
inexact. Only the integer comparisons enter the final proof.

Apply `log_bounds` for the negative slope and `rates` for the fractional
loss per cycle. All rates use the real least-squares estimator in
`Paper.Empirical.Fit`. No independence assumption on samples is used.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Regression
open Real Finset Paper.Empirical.Fit

variable {I : Type} [Fintype I]

def total (x : I → ℕ) : ℕ := ∑ i, x i

/-- The normal-equation determinant. -/
def det (x : I → ℕ) : ℕ := Fintype.card I * (∑ i, (x i)^2) - (total x)^2

def num (x y : I → ℕ) : ℕ := ∏ i, (y i)^(total x - Fintype.card I * x i)

def den (x y : I → ℕ) : ℕ := ∏ i, (y i)^(Fintype.card I * x i - total x)

abbrev Cert (x y : I → ℕ) (lo hi base : ℕ) :=
  0 < det x ∧ 0 < base ∧ 0 < lo ∧ 0 < hi ∧ (∀ i, 0 < y i) ∧
  lo^(det x) * den x y ≤ num x y * base^(det x) ∧
  num x y * base^(det x) ≤ hi^(det x) * den x y

noncomputable section

def axis (x : I → ℕ) (i : I) : ℝ := x i

def means (y : I → ℕ) (c : ℕ) (i : I) : ℝ := y i / (c : ℝ)

def coeff (x y : I → ℕ) (c : ℕ) : ℝ :=
  -slope (axis x) (fun i => log (means y c i))

variable [Nonempty I]

private theorem total_cast (x : I → ℕ) :
    (total x : ℝ) = (Fintype.card I : ℝ) * avg (axis x) := by
  rw [avg,mul_div_cancel₀ _ (by positivity)]
  simp [axis,total]

theorem det_cast {x : I → ℕ} (hd : 0 < det x) :
    (det x : ℝ) = (Fintype.card I : ℝ) * spread (axis x) := by
  have hsub : total x ^ 2 ≤ Fintype.card I * (∑ i, x i ^ 2) :=
    (Nat.sub_pos_iff_lt.mp hd).le
  have he (i : I) : centered (axis x) i ^ 2 =
      (x i : ℝ)^2 - 2 * avg (axis x) * (x i : ℝ) + (avg (axis x))^2 := by
    unfold centered axis
    ring
  rw [det,Nat.cast_sub hsub,Nat.cast_pow,Nat.cast_mul,Nat.cast_sum,spread]
  simp only [he,Nat.cast_pow,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul]
  have htot : (∑ i, (x i:ℝ)) = (Fintype.card I : ℝ) * avg (axis x) :=
    (Nat.cast_sum _ _).symm.trans (total_cast x)
  rw [htot,total_cast x]
  ring

private theorem weight (x : I → ℕ) (i : I) :
    (↑(total x - Fintype.card I * x i : ℕ) : ℝ) -
      (↑(Fintype.card I * x i - total x : ℕ) : ℝ) =
    -(Fintype.card I : ℝ) * centered (axis x) i := by
  rcases le_total (Fintype.card I * x i) (total x) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_mul,total_cast,centered]
    simp only [axis,Nat.cast_zero]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_mul,total_cast,centered]
    simp only [axis,Nat.cast_zero]
    ring

omit [Nonempty I] in
private theorem log_product (y e : I → ℕ) (hy : ∀ i, 0 < y i) :
    log (↑(∏ i, (y i)^(e i) : ℕ)) = ∑ i, (e i : ℝ) * log (y i) := by
  rw [Nat.cast_prod,log_prod]
  · simp only [Nat.cast_pow,log_pow]
  · intro i _
    have := hy i
    positivity

theorem normal_ip {x y : I → ℕ} {c : ℕ} (hc : 0 < c) (hy : ∀ i, 0 < y i) :
    log (num x y) - log (den x y) =
      -(Fintype.card I : ℝ) * (∑ i, centered (axis x) i * log (means y c i)) := by
  have hm : ∀ i, log (means y c i) = log (y i) - log c := by
    intro i
    have := hy i
    exact log_div (by positivity) (by positivity)
  rw [num,den,log_product y _ hy,log_product y _ hy,← sum_sub_distrib]
  simp only [hm,mul_sub,sum_sub_distrib,← sum_mul,sum_centered,zero_mul,sub_zero]
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul,weight,mul_assoc]

theorem identity {x y : I → ℕ} {c : ℕ} (hc : 0 < c) (hd : 0 < det x) (hy : ∀ i, 0 < y i) :
    coeff x y c = (log (num x y) - log (den x y)) / det x := by
  have ht (v : I → ℝ) : (∑ i, centered (axis x) i * centered v i) =
      ∑ i, centered (axis x) i * v i := by
    simp only [show ∀ i, centered v i = v i - avg v from fun _ => rfl,
      mul_sub,sum_sub_distrib,← sum_mul,sum_centered,zero_mul,sub_zero]
  rw [normal_ip hc hy,det_cast hd,coeff,slope,neg_mul,neg_div,ht]
  congr 1
  exact (mul_div_mul_left _ _ (show (Fintype.card I:ℝ) ≠ 0 by positivity)).symm

variable {x y : I → ℕ} {c lo hi base : ℕ}

/-- Both endpoints apply to the exact negative log-linear slope. -/
theorem log_bounds (hc : 0 < c) (h : Cert x y lo hi base) :
    log ((lo:ℝ)/base) ≤ coeff x y c ∧ coeff x y c ≤ log ((hi:ℝ)/base) := by
  obtain ⟨hd,hb,hl,hu,hy,h₁,h₂⟩ := h
  have hp : 0 < num x y := prod_pos fun i _ => pow_pos (hy i) _
  have hq : 0 < den x y := prod_pos fun i _ => pow_pos (hy i) _
  have h₃ := log_le_log (by positivity)
    (show (lo:ℝ)^(det x) * den x y ≤ (num x y:ℝ)*base^(det x) by exact_mod_cast h₁)
  have h₄ := log_le_log (by positivity)
    (show (num x y:ℝ)*base^(det x) ≤ (hi:ℝ)^(det x) * den x y by exact_mod_cast h₂)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at h₃ h₄
  rw [identity hc hd hy,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [h₃,h₄]

/-- The resulting per-cycle reduction in the exponential model. -/
theorem rates (hc : 0 < c) (h : Cert x y lo hi base) :
    1 - (base:ℝ)/lo ≤ decay (axis x) (means y c) ∧
    decay (axis x) (means y c) ≤ 1 - (base:ℝ)/hi := by
  obtain ⟨h₁,h₂⟩ := log_bounds hc h
  obtain ⟨_,hb,hl,hu,_⟩ := h
  have h₃ := exp_le_exp_of_le (neg_le_neg h₁)
  have h₄ := exp_le_exp_of_le (neg_le_neg h₂)
  rw [exp_neg (log _),exp_log (by positivity),inv_div,coeff,neg_neg] at h₃ h₄
  exact ⟨sub_le_sub_left h₃ _, sub_le_sub_left h₄ _⟩

end
end Paper.ReviewIterate.Regression
