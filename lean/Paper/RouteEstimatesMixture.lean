import Paper.RouteEstimatesStreams

/-!
# SM S9. Fresh choice from four cached paths on every shot

The independent replay first caches four conditional trajectories.
Each shot uses the no-fault branch with probability a. Otherwise it
uses a uniformly chosen cached path. This has the same expectation
as averaging five output batches with exact weights. It generally
has a different shot variance.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  {p : X → ℝ} {z : X} {K : X → Y → ℝ}

def mix (p : X → ℝ) (z : X) (r : Fin 4 → X) (K : X → Y → ℝ) (y : Y) :=
  p z * K z y + (1-p z) * empirical (fun x => K x y) r

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem mix_nonneg (hp : ∀ x, 0 ≤ p x) (hz : p z < 1) (hk : ∀ x y, 0 ≤ K x y)
    (r : Fin 4 → X) (y : Y) : 0 ≤ mix p z r K y :=
  add_nonneg (mul_nonneg (hp z) (hk z y))
    (mul_nonneg (sub_nonneg.mpr hz.le) (div_nonneg
      (sum_nonneg fun _ _ => hk _ y) (by positivity)))

omit [Fintype X] [DecidableEq X] in
theorem mix_mean (p : X → ℝ) (z : X) (r : Fin 4 → X) (K : X → Y → ℝ) (f : Y → ℝ) :
    mean (mix p z r K) f =
      p z * mean (K z) f + (1-p z) * empirical (fun x => mean (K x) f) r := by
  have he : (∑ y, empirical (fun x => K x y) r * f y) =
      empirical (fun x => mean (K x) f) r := by
    simp only [empirical,div_mul_eq_mul_div,← sum_div,sum_mul,mean]
    rw [sum_comm]
  rw [mean]
  simp only [mix,add_mul,sum_add_distrib,mul_assoc,← mul_sum,he]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem mix_sum (p : X → ℝ) (z : X) (r : Fin 4 → X) (sk : ∀ x, ∑ y, K x y = 1) :
    ∑ y, mix p z r K y = 1 := by
  have h := mix_mean p z r K (fun _ => 1)
  simp only [mean,mul_one,sk,empirical,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem cached_mean (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hz : p z < 1)
    (K : X → Y → ℝ) (f : Y → ℝ) :
    mean (iid (except p z)) (fun r : Fin 4 → X => mean (mix p z r K) f) =
      mean p (fun x => mean (K x) f) := by
  simp_rw [mix_mean]
  exact weighted_batch hp sp z hz (fun x => mean (K x) f) (by decide)

theorem cached_covariance (sp : ∑ x, p x = 1) (hz : p z < 1)
    (K H : X → Y → ℝ) (f g : Y → ℝ) :
    covariance (iid (except p z)) (fun r : Fin 4 → X => mean (mix p z r K) f)
        (fun r => mean (mix p z r H) g) =
      (1-p z)^2 / 4 * covariance (except p z)
        (fun x => mean (K x) f) (fun x => mean (H x) g) := by
  simp_rw [mix_mean]
  rw [affine_covariance (iid_sum (except_sum sp hz) 4),
    iid_covariance (except_sum sp hz) (by decide)]
  push_cast
  ring

theorem cached_variance (sp : ∑ x, p x = 1) (hz : p z < 1)
    (K : X → Y → ℝ) (f : Y → ℝ) :
    variance (iid (except p z)) (fun r : Fin 4 → X => mean (mix p z r K) f) =
      (1-p z)^2 / 4 * variance (except p z) (fun x => mean (K x) f) := by
  simpa only [diagonal] using cached_covariance sp hz K K f f

end
end Paper.RouteEstimates
