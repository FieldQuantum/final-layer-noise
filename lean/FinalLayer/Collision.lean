import FinalLayer.SwapLabels

/-! Forward collision mass. The entropy estimate follows from the tangent inequality for exp, allowing zero coefficients and avoiding a logarithm of the mass. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

theorem tilt_bound {a α : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (x : ℝ) :
    a * exp (α*x) ≤ (1-α)*a + α*exp x := by
  have h : exp (α*x) ≤ (1-α) + α*exp x := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(α*x))) (sub_nonneg.mpr hα')
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (x-α*x)) hα
    have hh : 1 ≤ (1-α)*exp (-(α*x)) + α*exp (x-α*x) := by linarith
    have he := mul_le_mul_of_nonneg_right hh (exp_pos (α*x)).le
    rwa [one_mul,add_mul,mul_assoc,mul_assoc,← exp_add,← exp_add,neg_add_cancel,
      sub_add_cancel,exp_zero,mul_one] at he
  apply (mul_le_mul_of_nonneg_left h ha).trans
  rw [mul_add,mul_comm a (1-α)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hu)

/-- A one-step mass estimate. The two exponential upper bounds are on the
coefficient mass and the partition function of label disagreements. -/
theorem mass_interpolation {I : Type*} (S : Finset I) (a u : I → ℝ)
    {α z y : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (hz : (∑ i ∈ S, a i) ≤ exp z) (hy : (∑ i ∈ S, exp (u i)) ≤ exp y) :
    (∑ i ∈ S, a i * exp (α*u i)) ≤ exp ((1-α)*z + α*y) := by
  let t := α*(y-z)
  have hh : ∀ i ∈ S, a i * exp (α*u i) ≤
      exp t * ((1-α)*a i + α*(exp (z-y)*exp (u i))) := by
    intro i hi
    have h := mul_le_mul_of_nonneg_left
      (tilt_bound (ha i hi).1 (ha i hi).2 hα hα' (z-y+u i)) (exp_pos t).le
    rwa [mul_left_comm _ (a i), ← exp_add,show t+α*(z-y+u i)=α*u i by unfold t;ring,
      exp_add (z-y)] at h
  apply (sum_le_sum hh).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have hh' := add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hα'))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (exp_pos (z-y)).le) hα)
  apply (mul_le_mul_of_nonneg_left hh' (exp_pos t).le).trans
  rw [← exp_add,sub_add_cancel,← add_mul,sub_add_cancel,one_mul,← exp_add]
  apply le_of_eq
  congr 1
  unfold t
  ring

theorem collision_step {V roots : Finset Point} {E : Finset Edge}
    (h : spans V E roots) {a : Finset Point → ℝ}
    {α z t b Z : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (ha : ∀ i ∈ V.powerset, 0 ≤ a i ∧ a i ≤ 1)
    (hz : (∑ i ∈ V.powerset, a i) ≤ exp z)
    (hstep : Z ≤ exp b * ∑ i ∈ V.powerset, a i * exp (α * (-t*(badEdges E i).card))) :
    Z ≤ exp ((1-α)*z + (b + α*(roots.card + (E.card:ℝ)*exp (-t)))) := by
  apply hstep.trans
  have hh := mass_interpolation V.powerset a _ hα hα' ha hz (coloring_partition h t)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos b).le).trans
  rw [← exp_add]
  exact le_of_eq (by congr 1;ring)

theorem collision_iterate {α z B : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hz : 0 ≤ z) (hb : 0 ≤ B) (Z : ℕ → ℝ) (g : ℕ)
    (h₀ : Z 0 ≤ exp z)
    (hs : ∀ j < g, ∀ x : ℝ, Z j ≤ exp x → Z (j+1) ≤ exp ((1-α)*x+B)) :
    Z g ≤ exp (exp (-α*g)*z + B/α) := by
  have ha : 0 ≤ 1-α := by linarith
  induction g with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,exp_zero,one_mul]
    exact h₀.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  | succ g ih =>
    apply (hs g (by omega) _ (ih (fun j hj => hs j (by omega)))).trans
    apply exp_le_exp.mpr
    have he : 1-α ≤ exp (-α) := by linarith [add_one_le_exp (-α)]
    have hh := mul_le_mul_of_nonneg_right he (mul_nonneg (exp_pos (-α*g)).le hz)
    rw [Nat.cast_add,Nat.cast_one,mul_add (-α) (g:ℝ),mul_one,exp_add]
    have hp : (1-α)*(B/α)+B=B/α := by field_simp; ring
    linarith

theorem coefficient_cap {I : Type*} (S : Finset I) (a : I → ℝ) (r : I → I → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hr : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ r i j)
    (hd : ∀ j ∈ S, r j j = 1) (purity : ∀ j ∈ S, (∑ i ∈ S, a i * r i j) ≤ 1) :
    ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1 := by
  intro i hi
  have he := single_le_sum (s := S) (f := fun j => a j * r j i)
    (fun j hj => mul_nonneg (ha j hj) (hr j hj i hi)) hi
  simp only [hd i hi,mul_one] at he
  exact ⟨ha _ hi,he.trans (purity _ hi)⟩

end
end FinalLayer
