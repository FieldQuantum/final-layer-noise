import Paper.RouteEstimatesStreams

/-!
# SM S9. Shared paths and fresh output streams

Each of four sampled records drives all the depths. The no-fault branch
is weighted separately. Fresh output samples are drawn from each branch.
The covariance between distinct depths retains the contribution due
to the shared conditional records.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
  {p : X → ℝ} {z : X} {m : D → ℕ} {K : X → D → Y → ℝ}

def paths (p : X → ℝ) (z : X) (m : D → ℕ) (K : X → D → Y → ℝ) :=
  fourLaw p z (fun x => streams m (K x))

def statistic (p : X → ℝ) (z : X) (m : D → ℕ) (d : D) (f : Y → ℝ) :=
  four p z (fun _ => observe m d f)

omit [Fintype X] [DecidableEq D] [Fintype Y] in
theorem paths_nonneg (hp : ∀ x, 0 ≤ p x) (hz : p z < 1)
    (hk : ∀ x d y, 0 ≤ K x d y) (v : Four X (Records m Y)) : 0 ≤ paths p z m K v :=
  four_nonneg hp hz (fun x => streams_nonneg m (hk x)) v

theorem paths_sum (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) (m : D → ℕ) : ∑ v, paths p z m K v = 1 :=
  four_sum sp hz (fun x => streams_sum m (sk x))

theorem paths_mean (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    mean (paths p z m K) (statistic p z m d f) =
      mean p (fun x => mean (K x d) f) := by
  rw [paths,statistic,four_mean hp sp hz (fun x => streams_sum m (sk x))]
  simp_rw [fun x => streams_mean (sk x) d hm f]

theorem paths_covariance (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) {d e : D} (hne : d ≠ e)
    (hd : 0 < m d) (he : 0 < m e) (f g : Y → ℝ) :
    covariance (paths p z m K) (statistic p z m d f) (statistic p z m e g) =
      (1-p z)^2 / 4 * covariance (except p z)
        (fun x => mean (K x d) f) (fun x => mean (K x e) g) := by
  rw [paths,statistic,statistic,four_covariance sp hz (fun x => streams_sum m (sk x))]
  simp_rw [fun x => streams_cross m (sk x) hne f g,fun x => streams_mean (sk x) d hd f,
    fun x => streams_mean (sk x) e he g]
  rw [constant_mean (except_sum sp hz),mul_zero,zero_add,add_zero]

theorem paths_variance (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    variance (paths p z m K) (statistic p z m d f) =
      (p z)^2 * (variance (K z d) f / m d) +
      (1-p z)^2 / 4 * (variance (except p z) (fun x => mean (K x d) f) +
        mean (except p z) (fun x => variance (K x d) f / m d)) := by
  rw [paths,statistic,four_variance sp hz (fun x => streams_sum m (sk x))]
  simp_rw [fun x => streams_variance (sk x) d hm f,fun x => streams_mean (sk x) d hm f]

end
end Paper.RouteEstimates
