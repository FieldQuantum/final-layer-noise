import Paper.RouteEstimatesCovariance

/-!
# SM S9. Combining independently sampled strata

The no-fault contribution and the average over fault records are
combined with their exact masses before forming any product of patch
scores. Covariance is computed for two readouts of the same experiment.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical.Sharing
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

theorem constant_mean (sp : ∑ x, p x = 1) (a : ℝ) :
    mean p (fun _ => a) = a := by rw [mean,← sum_mul,sp,one_mul]

theorem affine_mean (sp : ∑ x, p x = 1) (a b : ℝ) (f : X → ℝ) :
    mean p (fun x => a + b * f x) = a + b * mean p f := by
  simp only [mean,mul_add,sum_add_distrib,← sum_mul,sp,one_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem affine_covariance (sp : ∑ x, p x = 1) (a b c d : ℝ) (f g : X → ℝ) :
    covariance p (fun x => a + b * f x) (fun x => c + d * g x) =
      b * d * covariance p f g := by
  rw [covariance,affine_mean sp,affine_mean sp,covariance,mean]
  conv_rhs => rw [mean,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

def independent (p : X → ℝ) (q : Y → ℝ) : X × Y → ℝ := joint p (fun _ => q)

def combine (a b : ℝ) (f : X → ℝ) (g : Y → ℝ) (v : X × Y) := a*f v.1 + b*g v.2

theorem combine_mean (sp : ∑ x, p x = 1) (sq : ∑ y, q y = 1) (a b : ℝ)
    (f : X → ℝ) (g : Y → ℝ) :
    mean (independent p q) (combine a b f g) = a*mean p f + b*mean q g := by
  unfold independent combine
  rw [joint_mean p _ (fun x y => a*f x + b*g y)]
  simp_rw [fun x => affine_mean sq (a*f x) b g]
  rw [show (fun x => a*f x + b*mean q g) = (fun x => b*mean q g + a*f x) from
    funext fun x => add_comm _ _,affine_mean sp,add_comm]

theorem combine_covariance (sp : ∑ x, p x = 1) (sq : ∑ y, q y = 1) (a b : ℝ)
    (f f' : X → ℝ) (g g' : Y → ℝ) :
    covariance (independent p q) (combine a b f g) (combine a b f' g') =
      a^2 * covariance p f f' + b^2 * covariance q g g' := by
  unfold independent combine
  rw [joint_covariance sp (K := fun _ => q) (fun _ => sq)
    (fun x y => a*f x + b*g y) (fun x y => a*f' x + b*g' y)]
  simp_rw [fun x => affine_mean sq (a*f x) b g,fun x => affine_mean sq (a*f' x) b g',
    fun x => affine_covariance sq (a*f x) b (a*f' x) b g g']
  rw [constant_mean sp,show (fun x => a*f x + b*mean q g) =
    (fun x => b*mean q g + a*f x) from funext fun x => add_comm _ _,
    show (fun x => a*f' x + b*mean q g') = (fun x => b*mean q g' + a*f' x)
      from funext fun x => add_comm _ _,affine_covariance sp,pow_two a,pow_two b]

end
end Paper.RouteEstimates
