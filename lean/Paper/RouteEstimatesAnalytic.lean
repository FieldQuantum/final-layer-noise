import Paper.RouteEstimatesMarks

/-!
# SM S9. Weighting invisible faults with a full-depth conditional sample

Let H be a known set of trajectories with the same expected score as
the clear branch, including the clear path itself. Its mass can be
credited analytically to that branch. In a list conditioned only on at
least one full-depth fault, the members of H must then contribute zero
to the residual term. The divisor remains four.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  {q : X → ℝ} {K : X → Y → ℝ} {z : X}

def residual (H : Finset X) (f : X → Y → ℝ) (x : X) (y : Y) :=
  if x ∈ H then 0 else f x y

def analytic (q : X → ℝ) (z : X) (H : Finset X) (f : X → Y → ℝ) : Four X Y → ℝ :=
  combine (∑ x ∈ H, q x) (1-q z) (f z)
    (empirical fun p : X × Y => residual H f p.1 p.2)

omit [Fintype X] in
theorem residual_mean (K : X → Y → ℝ) (H : Finset X) (f : X → Y → ℝ) (x : X) :
    mean (K x) (residual H f x) = if x ∈ H then 0 else mean (K x) (f x) := by
  by_cases hx : x ∈ H <;> simp [mean,residual,hx]

theorem analytic_mean (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1) (hz : q z < 1)
    (sk : ∀ x, ∑ y, K x y = 1) {H : Finset X} (hH : z ∈ H)
    (f : X → Y → ℝ) (hf : ∀ x ∈ H, mean (K x) (f x) = mean (K z) (f z)) :
    mean (fourLaw q z K) (analytic q z H f) = mean q (fun x => mean (K x) (f x)) := by
  have hj := joint_sum (except_sum sq hz) sk
  rw [fourLaw,analytic,combine_mean (sk z) (iid_sum hj 4),empirical_mean hj _ (by decide),
    joint_mean _ _ (residual H f)]
  have he := Conditional.split hq sq z (fun x => mean (K x) (residual H f x))
  rw [residual_mean K H f z,if_pos hH,mul_zero,zero_add] at he
  have expand (g : X → ℝ) : mean q g = ∑ x, q x * g x := rfl
  rw [← he,expand,expand,sum_mul,← sum_add_sum_compl H
    (fun x => q x * mean (K x) (f x))]
  congr 1
  · exact sum_congr rfl fun x hx => congrArg (q x * ·) (hf x hx).symm
  · rw [← sum_add_sum_compl H,sum_eq_zero (fun x hx => by
      rw [residual_mean,if_pos hx,mul_zero]),zero_add]
    exact sum_congr rfl fun x hx => by rw [residual_mean,if_neg (mem_compl.mp hx)]

theorem analytic_covariance (sq : ∑ x, q x = 1) (hz : q z < 1)
    (sk : ∀ x, ∑ y, K x y = 1) (H J : Finset X) (f g : X → Y → ℝ) :
    covariance (fourLaw q z K) (analytic q z H f) (analytic q z J g) =
      (∑ x ∈ H, q x) * (∑ x ∈ J, q x) * covariance (K z) (f z) (g z) +
      (1-q z)^2 / 4 * covariance (joint (except q z) K)
        (fun a => residual H f a.1 a.2) (fun a => residual J g a.1 a.2) := by
  have hj := joint_sum (except_sum sq hz) sk
  have he (A : Finset X) (u : X → Y → ℝ) : analytic q z A u =
      combine 1 (1-q z) (fun y => 0 + (∑ x ∈ A, q x) * u z y)
        (empirical fun p : X × Y => residual A u p.1 p.2) := by
    ext a
    simp [analytic,combine]
  rw [fourLaw,he,he,combine_covariance (sk z) (iid_sum hj 4),
    affine_covariance (sk z),iid_covariance hj (by decide)]
  push_cast
  ring

end
end Paper.RouteEstimates
