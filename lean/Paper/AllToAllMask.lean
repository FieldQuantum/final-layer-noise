import Paper.SquareFarProduct
import Mathlib.Algebra.Order.Chebyshev

/-! Classical probability steps for S8. The distance is evaluated for the individual
distribution before squaring or mixing, including when the retained cube is empty. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer Paper.Sampler Paper.ChannelsConcrete
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

open Paper.SquareFar (uniform)

omit [DecidableEq V] in
theorem uniform_product (x : V → Bool) :
    uniform V x = ∏ i, bit (1 / 2) (x i) := by
  have h (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  simp only [uniform,h,prod_const,card_univ]

/-- Parseval for the unnormalized Walsh transform of the probability mass. -/
theorem collision_walsh (p : (V → Bool) → ℝ) :
    2 ^ Fintype.card V * ∑ x, p x ^ 2 = ∑ A, walsh p A ^ 2 := by
  symm
  calc
    _ = ∑ A, ∑ x, p x * signedWalsh p x A := by
      apply sum_congr rfl
      intro A _
      rw [sq]
      conv_lhs => rhs; unfold walsh
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by unfold signedWalsh; ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x _ => by rw [← mul_sum, walsh_invert]; ring

theorem tv_collision {p : (V → Bool) → ℝ} (hp : ∑ x, p x = 1) :
    4 * tv p (uniform V) ^ 2 ≤ 2 ^ Fintype.card V * ∑ x, p x ^ 2 - 1 := by
  let D := (2 : ℝ) ^ Fintype.card V
  have hd : ((univ : Finset (V → Bool)).card : ℝ) = D := by
    simp [D, Fintype.card_fun]
  have hpos : 0 < D := by unfold D; positivity
  have hu (x : V → Bool) : uniform V x = D⁻¹ := by simp [uniform, D]
  calc
    _ = (∑ x, |p x - D⁻¹|) ^ 2 := by simp_rw [tv, hu]; ring
    _ ≤ ((univ : Finset (V → Bool)).card : ℝ) * ∑ x, |p x - D⁻¹| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = _ := by
      simp only [sq_abs, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        hp, sum_const, nsmul_eq_mul, hd]
      change D * (_ - _ + _) = D * _ - 1
      field_simp
      ring


theorem marginal_tv {p : (V → Bool) → ℝ} (hp : ∑ x, p x = 1) (T : Finset V) :
    4 * tv (marginalDist p T) (uniform ↥T) ^ 2 ≤
      (∑ A : Finset ↥T, walsh p (A.image Subtype.val) ^ 2) - 1 := by
  have h := tv_collision (SquareFar.marginal_sum hp T)
  simp_rw [collision_walsh, SquareFar.walsh_marginal] at h
  exact h

theorem push_uniform (S : Finset V) :
    push (uniform ↥(univ \ S)) (fillKernel (1 / 2) S) = uniform V := by
  funext x
  have he (y : ↥(univ \ S) → Bool) :
      agreeOn (univ \ S) (pad (univ \ S) y) x ↔ Paper.Sampler.restrict (univ \ S) x = y := by
    rw [agreeOn_pad_iff (Subset.rfl : univ \ S ⊆ univ \ S)]
    exact funext_iff.symm
  simp only [push, fillKernel, he, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq, uniform_product]
  unfold Paper.Sampler.restrict
  rw [prod_coe_sort (univ \ S) (fun i => bit (1/2) (x i)), prod_sdiff (subset_univ S)]


theorem mask_sum (γ : ℝ) : ∑ S : Finset V, maskWeight γ S = 1 := by
  simpa only [powerset_univ] using mask_normalized (I := V) γ

theorem mask_half_moment (γ : ℝ) :
    ∑ S : Finset V, maskWeight γ S * (1/2 : ℝ)^S.card =
      (1-γ/2) ^ Fintype.card V := by
  have h := prod_add (fun _ : V => γ * (1/2)) (fun _ => 1-γ) univ
  rw [prod_const, card_univ, show γ * (1/2) + (1-γ) = 1-γ/2 by ring, powerset_univ] at h
  rw [h]
  exact sum_congr rfl fun S _ => by rw [maskWeight, prod_const, prod_const, mul_pow]; ring

theorem finite_jensen {I : Type} [Fintype I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (f : I → ℝ) :
    (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * f i ^ 2 := by
  let m := ∑ i, w i * f i
  have h : 0 ≤ ∑ i, w i * (f i - m) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have he (i) : w i * (f i - m) ^ 2 =
      w i * f i ^ 2 - w i * f i * (2 * m) + w i * m ^ 2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, hs] at h
  dsimp only [m] at h
  linarith

/-- The square is bounded by conditionally averaging over masks before any circuit average. -/
theorem mask_tv_sq {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (p : (V → Bool) → ℝ) :
    tv (SquareFar.depol γ p) (uniform V) ^ 2 ≤
      ∑ S : Finset V, maskWeight γ S *
        tv (marginalDist p (univ \ S)) (uniform ↥(univ \ S)) ^ 2 := by
  rw [SquareFar.depol_mask_mixture]
  have hw (S : Finset V) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
  have h := tv_readout hw (fun S => marginalDist p (univ \ S))
    (fun S => uniform ↥(univ \ S)) (fun S => fillKernel (1/2) S)
    (fillKernel_stochastic (by norm_num) (by norm_num))
  have hu : push (maskWeight γ) (fun S : Finset V =>
      push (uniform ↥(univ \ S)) (fillKernel (1/2) S)) = uniform V := by
    funext x
    simp only [push_uniform]
    rw [push, ← sum_mul, mask_sum, one_mul]
  rw [hu] at h
  exact (pow_le_pow_left₀ (by unfold tv; positivity) h 2).trans
    (finite_jensen hw (mask_sum γ) (fun S => tv (marginalDist p (univ \ S))
      (uniform ↥(univ \ S))))

end
end Paper.AllToAll
