import Paper.RouteEstimatesMixture
import Paper.RouteEstimatesShared

/-!
# SM S9. Covariance of a replay with shared trajectories

Changing from fixed weights on batches to choosing a cached record
on each shot preserves the mean and the covariance between distinct
depths with fresh conditional output streams. Within one depth the
variance has a term that persists even for large shot counts.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
  {p : X → ℝ} {z : X} {m : D → ℕ} {K : X → D → Y → ℝ}

abbrev Replay (X : Type) (m : D → ℕ) (Y : Type) := (Fin 4 → X) × Records m Y

def cached (p : X → ℝ) (z : X) (K : X → D → Y → ℝ) (r : Fin 4 → X) (d : D) :=
  mix p z r (fun x => K x d)

def replayLaw (p : X → ℝ) (z : X) (m : D → ℕ) (K : X → D → Y → ℝ) :=
  joint (iid (except p z)) (fun r => streams m (cached p z K r))

def replayStat (m : D → ℕ) (d : D) (f : Y → ℝ) (r : Replay X m Y) := observe m d f r.2

omit [Fintype X] [DecidableEq D] [Fintype Y] in
theorem replay_nonneg (hp : ∀ x, 0 ≤ p x) (hz : p z < 1)
    (hk : ∀ x d y, 0 ≤ K x d y) (r : Replay X m Y) : 0 ≤ replayLaw p z m K r :=
  joint_nonneg (iid_nonneg (except_nonneg hp hz.le))
    (fun t => streams_nonneg m (fun d => mix_nonneg hp hz (fun x => hk x d) t)) r

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
theorem cached_sum (p : X → ℝ) (z : X) (sk : ∀ x d, ∑ y, K x d y = 1) (r : Fin 4 → X)
    (d : D) : ∑ y, cached p z K r d y = 1 :=
  mix_sum p z r (K := fun x => K x d) (fun x => sk x d)

theorem replay_sum (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) (m : D → ℕ) :
    ∑ r, replayLaw p z m K r = 1 :=
  joint_sum (iid_sum (except_sum sp hz) 4) (fun r => streams_sum m (cached_sum p z sk r))

theorem replay_mean (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    mean (replayLaw p z m K) (replayStat m d f) = mean p (fun x => mean (K x d) f) := by
  unfold replayLaw replayStat
  rw [joint_mean _ _ (fun _ => observe m d f)]
  simp_rw [fun r => streams_mean (cached_sum p z sk r) d hm f]
  exact cached_mean hp sp hz (fun x => K x d) f

theorem replay_covariance (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) {d e : D} (hne : d ≠ e)
    (hd : 0 < m d) (he : 0 < m e) (f g : Y → ℝ) :
    covariance (replayLaw p z m K) (replayStat m d f) (replayStat m e g) =
      (1-p z)^2 / 4 * covariance (except p z)
        (fun x => mean (K x d) f) (fun x => mean (K x e) g) := by
  have sr := iid_sum (except_sum sp hz) 4
  unfold replayLaw replayStat
  rw [joint_covariance sr (fun r => streams_sum m (cached_sum p z sk r))
    (fun _ => observe m d f) (fun _ => observe m e g)]
  simp_rw [fun r => streams_mean (cached_sum p z sk r) d hd f,
    fun r => streams_mean (cached_sum p z sk r) e he g,
    fun r => streams_cross m (cached_sum p z sk r) hne f g]
  rw [constant_mean sr,add_zero]
  exact cached_covariance sp hz (fun x => K x d) (fun x => K x e) f g

theorem replay_variance (sp : ∑ x, p x = 1) (hz : p z < 1)
    (sk : ∀ x d, ∑ y, K x d y = 1) (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    variance (replayLaw p z m K) (replayStat m d f) =
      (1-p z)^2 / 4 * variance (except p z) (fun x => mean (K x d) f) +
        mean (iid (except p z)) (fun r => variance (cached p z K r d) f / m d) := by
  unfold replayLaw replayStat
  rw [← diagonal,joint_covariance (iid_sum (except_sum sp hz) 4)
    (fun r => streams_sum m (cached_sum p z sk r))
    (fun _ => observe m d f) (fun _ => observe m d f)]
  simp_rw [diagonal,fun r => streams_mean (cached_sum p z sk r) d hm f,
    fun r => streams_variance (cached_sum p z sk r) d hm f]
  exact congrArg (· + _) (cached_variance sp hz (fun x => K x d) f)

end
end Paper.RouteEstimates
