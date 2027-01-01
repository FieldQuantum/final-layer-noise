import Paper.RouteEstimatesIndependent

/-!
# SM S9. Four conditional fault trajectories per patch

The value at the no-fault record and each of the four conditional
values may themselves be estimated from output batches. For this
sampling design the five batches are independent given their records.
The two functions in the covariance formula may examine different
depths of the same run and may share output data.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

abbrev Four (X Y : Type) := Y × (Fin 4 → X × Y)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  {q : X → ℝ} {K : X → Y → ℝ} {z : X}

def fourLaw (q : X → ℝ) (z : X) (K : X → Y → ℝ) : Four X Y → ℝ :=
  independent (K z) (iid (joint (except q z) K))

def four (q : X → ℝ) (z : X) (f : X → Y → ℝ) : Four X Y → ℝ :=
  combine (q z) (1-q z) (f z) (empirical fun p : X × Y => f p.1 p.2)

omit [Fintype X] [Fintype Y] in
theorem four_nonneg (hq : ∀ x, 0 ≤ q x) (hz : q z < 1) (hk : ∀ x y, 0 ≤ K x y)
    (r : Four X Y) : 0 ≤ fourLaw q z K r :=
  mul_nonneg (hk z _) (iid_nonneg (joint_nonneg (except_nonneg hq hz.le) hk) _)

theorem four_sum (sq : ∑ x, q x = 1) (hz : q z < 1) (sk : ∀ x, ∑ y, K x y = 1) :
    ∑ r, fourLaw q z K r = 1 :=
  joint_sum (sk z) (fun _ => iid_sum (joint_sum (except_sum sq hz) sk) 4)

theorem four_mean (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1) (hz : q z < 1)
    (sk : ∀ x, ∑ y, K x y = 1) (f : X → Y → ℝ) :
    mean (fourLaw q z K) (four q z f) = mean q (fun x => mean (K x) (f x)) := by
  have hj := joint_sum (except_sum sq hz) sk
  rw [fourLaw,four,combine_mean (sk z) (iid_sum hj 4),empirical_mean hj _ (by decide),
    joint_mean]
  exact (Conditional.split hq sq z (fun x => mean (K x) (f x))).symm

theorem four_covariance (sq : ∑ x, q x = 1) (hz : q z < 1)
    (sk : ∀ x, ∑ y, K x y = 1) (f g : X → Y → ℝ) :
    covariance (fourLaw q z K) (four q z f) (four q z g) =
      (q z)^2 * covariance (K z) (f z) (g z) +
      (1-q z)^2 / 4 * (covariance (except q z)
        (fun x => mean (K x) (f x)) (fun x => mean (K x) (g x)) +
        mean (except q z) (fun x => covariance (K x) (f x) (g x))) := by
  have hj := joint_sum (except_sum sq hz) sk
  rw [fourLaw,four,four,combine_covariance (sk z) (iid_sum hj 4),
    iid_covariance hj (by decide),joint_covariance (except_sum sq hz) sk]
  push_cast
  ring

theorem four_variance (sq : ∑ x, q x = 1) (hz : q z < 1)
    (sk : ∀ x, ∑ y, K x y = 1) (f : X → Y → ℝ) :
    variance (fourLaw q z K) (four q z f) =
      (q z)^2 * variance (K z) (f z) +
      (1-q z)^2 / 4 * (variance (except q z) (fun x => mean (K x) (f x)) +
        mean (except q z) (fun x => variance (K x) (f x))) := by
  simpa only [diagonal] using four_covariance sq hz sk f f

/-- Exact evaluation of the clear branch also fits the same weighting
rule, with only the four nonempty records sampled. -/
theorem four_fixed_clear (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1) (hz : q z < 1)
    (sk : ∀ x, ∑ y, K x y = 1) (f : X → Y → ℝ) :
    mean (iid (joint (except q z) K)) (fun r : Fin 4 → X × Y =>
      q z * mean (K z) (f z) + (1-q z) * empirical (fun p : X × Y => f p.1 p.2) r) =
        mean q (fun x => mean (K x) (f x)) := by
  have hj := joint_sum (except_sum sq hz) sk
  rw [affine_mean (iid_sum hj 4),empirical_mean hj _ (by decide),joint_mean]
  exact (Conditional.split hq sq z (fun x => mean (K x) (f x))).symm

end
end Paper.RouteEstimates
