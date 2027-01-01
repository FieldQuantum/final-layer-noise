import Paper.ProtocolWeightJoint

/-!
# SM S9. Reusing a weighted cache across circuit depths

The same cache and its total weight are used at all depths. Within a
depth we draw a fresh shot, including its branch, each time. The cache
is sampled once per run. Multiplication by the weight occurs outside
the shot average.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Batch

open Finset Paper.ObservableMean Paper.Empirical.Sharing Paper.RouteEstimates
noncomputable section

variable {C Y D : Type} [Fintype C] [Fintype Y] [Fintype D] [DecidableEq D]
  {p : C → ℝ} {m : D → ℕ} {Q : C → D → Y → ℝ}

def run (p : C → ℝ) (m : D → ℕ) (Q : C → D → Y → ℝ) :=
  joint p (fun t => streams m (Q t))

def report (W : C → ℝ) (m : D → ℕ) (d : D) (f : C → Y → ℝ)
    (a : C × Records m Y) :=
  W a.1 * observe m d (f a.1) a.2

omit [Fintype C] [Fintype Y] [DecidableEq D] in
theorem nonneg (hp : ∀ t, 0 ≤ p t) (hq : ∀ t d y, 0 ≤ Q t d y) (m : D → ℕ) (a) :
    0 ≤ run p m Q a :=
  joint_nonneg hp (fun t => streams_nonneg m (hq t)) a

theorem normalized (sp : ∑ t, p t = 1) (sq : ∀ t d, ∑ y, Q t d y = 1) (m : D → ℕ) :
    ∑ a, run p m Q a = 1 := joint_sum sp fun t => streams_sum m (sq t)

private theorem times {A : Type} [Fintype A] (u f : A → ℝ) (w : ℝ) :
    mean u (fun a => w * f a) = w * mean u f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype C] [Fintype Y] [Fintype D] [DecidableEq D] in
private theorem report_eq (W : C → ℝ) (m : D → ℕ) (d : D) (f : C → Y → ℝ)
    (a : C × Records m Y) :
    report W m d f a = 0 + W a.1 * observe m d (f a.1) a.2 := by simp [report]

theorem expectation (p : C → ℝ) (sq : ∀ t d, ∑ y, Q t d y = 1)
    (W : C → ℝ) (d : D) (hm : 0 < m d) (f : C → Y → ℝ) :
    mean (run p m Q) (report W m d f) =
      mean p (fun t => W t * mean (Q t d) (f t)) := by
  unfold run report
  rw [joint_mean p _ (fun t r => W t * observe m d (f t) r)]
  simp_rw [times,fun t => streams_mean (sq t) d hm (f t)]

theorem cross (sp : ∑ t, p t = 1) (sq : ∀ t d, ∑ y, Q t d y = 1)
    (W : C → ℝ) {d e : D} (hne : d ≠ e) (hd : 0 < m d) (he : 0 < m e)
    (f g : C → Y → ℝ) :
    covariance (run p m Q) (report W m d f) (report W m e g) =
      covariance p (fun t => W t * mean (Q t d) (f t))
        (fun t => W t * mean (Q t e) (g t)) := by
  have ss (t) := streams_sum m (sq t)
  unfold run
  rw [show report W m d f =
      fun a => 0 + W a.1 * observe m d (f a.1) a.2 from funext (report_eq W m d f),
    show report W m e g =
      fun a => 0 + W a.1 * observe m e (g a.1) a.2 from funext (report_eq W m e g)]
  rw [joint_covariance sp ss (fun t r => 0 + W t * observe m d (f t) r)
    (fun t r => 0 + W t * observe m e (g t) r)]
  simp_rw [fun t => affine_mean (ss t) 0 (W t),
    fun t => affine_covariance (ss t) 0 (W t) 0 (W t),
    fun t => streams_mean (sq t) d hd (f t),fun t => streams_mean (sq t) e he (g t),
    fun t => streams_cross m (sq t) hne (f t) (g t),mul_zero,zero_add]
  rw [constant_mean sp,add_zero]

theorem variance_eq (sp : ∑ t, p t = 1) (sq : ∀ t d, ∑ y, Q t d y = 1)
    (W : C → ℝ) (d : D) (hm : 0 < m d) (f : C → Y → ℝ) :
    variance (run p m Q) (report W m d f) =
      variance p (fun t => W t * mean (Q t d) (f t)) +
        mean p (fun t => (W t)^2 * (variance (Q t d) (f t) / m d)) := by
  have ss (t) := streams_sum m (sq t)
  rw [← diagonal,run,show report W m d f =
      fun a => 0 + W a.1 * observe m d (f a.1) a.2 from funext (report_eq W m d f)]
  rw [joint_covariance sp ss (fun t r => 0 + W t * observe m d (f t) r)
    (fun t r => 0 + W t * observe m d (f t) r)]
  simp_rw [fun t => affine_mean (ss t) 0 (W t),
    fun t => affine_covariance (ss t) 0 (W t) 0 (W t),
    fun t => streams_mean (sq t) d hm (f t),diagonal,
    fun t => streams_variance (sq t) d hm (f t),zero_add,pow_two]

end
end Paper.ProtocolWeight.Batch
