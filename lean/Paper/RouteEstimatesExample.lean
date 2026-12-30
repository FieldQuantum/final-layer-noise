import Paper.RouteEstimatesInstances

/-!
# SM S9. Nonzero covariance from a shared prefix

Two independent fair fault indicators describe an early location and
a late location. At two different depths the observable reads the
early indicator. The covariance is positive for all positive output
batch sizes, even with conditionally independent output streams.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Example

open Finset Paper.ObservableMean Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

def law (_ : Bool × Bool) : ℝ := 1/4

def early (x : Bool × Bool) (_ : Bool) (y : Bool) : ℝ := if y = x.1 then 1 else 0

def value (y : Bool) : ℝ := if y then 1 else 0

theorem shared_positive {m : Bool → ℕ} (hm : ∀ i, 0 < m i) :
    let z := (false,false)
    covariance (paths law z m early) (statistic law z m false value)
      (statistic law z m true value) = 1/32 ∧
    covariance (replayLaw law z m early) (replayStat m false value)
      (replayStat m true value) = 1/32 := by
  intro z
  have hs : ∑ x, law x = 1 := by norm_num [law]
  have hz : law z < 1 := by norm_num [law]
  have sk (x d) : ∑ y, early x d y = 1 := by simp [early]
  have hne : false ≠ true := by decide
  rw [paths_covariance hs hz sk hne (hm false) (hm true),
    replay_covariance hs hz sk hne (hm false) (hm true)]
  norm_num [mean,covariance,law,z,early,value,except,Fintype.sum_prod_type,Fintype.sum_bool]

end
end Paper.RouteEstimates.Example
