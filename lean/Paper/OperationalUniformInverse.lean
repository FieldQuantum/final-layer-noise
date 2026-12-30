import Paper.SquareFarProduct

/-! # Reverse TV inequality for classical readout depolarization

A signed two-by-two matrix is a scaled inverse at every physical rate.
After tensoring, absolute row sums remain one. This also covers the
singular endpoint, since there is no division by the attenuation factor.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Finset FinalLayer Paper.SquareFar
noncomputable section

variable {V : Type} [Fintype V] {γ : ℝ}

/-- Negate the two off-diagonal entries of the readout matrix. -/
def signedBit (γ : ℝ) (x y : Bool) : ℝ := if x = y then 1 - γ/2 else -γ/2

theorem signedBit_abs (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (x y : Bool) :
    |signedBit γ x y| = depBit γ x y := by
  rw [signedBit,depBit_eq]
  split
  · exact abs_of_nonneg (by linarith)
  · rw [abs_of_nonpos (by linarith : -γ/2 ≤ 0)]
    ring

theorem signedBit_cancel (γ : ℝ) (x z : Bool) :
    ∑ y, depBit γ x y * signedBit γ y z = if x = z then 1-γ else 0 := by
  cases x <;> cases z <;> simp [Fintype.sum_bool,signedBit,depBit_eq] <;> ring

def signedKernel (γ : ℝ) (x y : V → Bool) : ℝ := ∏ i, signedBit γ (x i) (y i)

variable [DecidableEq V]

theorem signedKernel_abs (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (x : V → Bool) :
    ∑ y, |signedKernel γ x y| = 1 := by
  simp only [signedKernel,Finset.abs_prod,signedBit_abs h₀ h₁]
  rw [← Fintype.prod_sum (fun i b => depBit γ (x i) b)]
  simp only [(depBit_stochastic h₀ h₁).2,prod_const_one]

theorem signedKernel_cancel (γ : ℝ) (p : (V → Bool) → ℝ) (z : V → Bool) :
    push (depol γ p) (signedKernel γ) z = (1-γ)^Fintype.card V * p z := by
  classical
  unfold depol signedKernel push
  simp_rw [sum_mul,mul_assoc,← prod_mul_distrib]
  rw [sum_comm]
  have h (x : V → Bool) := Fintype.prod_sum (fun i b => depBit γ (x i) b * signedBit γ b (z i))
  simp_rw [← mul_sum,← h,signedBit_cancel]
  rw [sum_eq_single z]
  · simp [mul_comm]
  · intro x _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
  · simp

/-- The signed kernel contracts the sum of absolute differences. -/
theorem signed_contracts (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (p q : (V → Bool) → ℝ) :
    tv (push p (signedKernel γ)) (push q (signedKernel γ)) ≤ tv p q := by
  unfold tv push
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |p x - q x| * |signedKernel γ x y| := by
      refine sum_le_sum fun y _ => ?_
      rw [← sum_sub_distrib]
      simp_rw [← sub_mul,← abs_mul]
      exact abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum,signedKernel_abs h₀ h₁,mul_one]

/-- An arbitrary change of ideal output law loses at most a factor of
(1−γ)ⁿ under tensor-product depolarization in the reverse TV inequality. -/
theorem depol_tv_lower (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (p q : (V → Bool) → ℝ) :
    (1-γ)^Fintype.card V * tv p q ≤ tv (depol γ p) (depol γ q) := by
  have h := signed_contracts h₀ h₁ (depol γ p) (depol γ q)
  unfold tv at h ⊢
  simp only [signedKernel_cancel,← mul_sub,abs_mul,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h₁) (Fintype.card V)),← mul_sum] at h
  rw [← mul_div_assoc]
  exact h

theorem depol_uniform (γ : ℝ) : depol γ (uniform V) = uniform V := by
  funext x
  unfold uniform depol push
  rw [← mul_sum,← Fintype.prod_sum (fun i b => depBit γ b (x i))]
  have h (i : V) : ∑ b, depBit γ b (x i) = 1 := by
    cases hx : x i <;> simp [Fintype.sum_bool,depBit_eq]
  simp only [h,prod_const_one,mul_one]

theorem depol_uniform_lower (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (p : (V → Bool) → ℝ) :
    (1-γ)^Fintype.card V * tv p (uniform V) ≤ tv (depol γ p) (uniform V) := by
  simpa only [depol_uniform] using depol_tv_lower h₀ h₁ p (uniform V)

end
end Paper.OperationalUniform
