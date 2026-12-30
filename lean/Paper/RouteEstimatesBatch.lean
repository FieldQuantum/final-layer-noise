import Paper.RouteEstimatesDraw

/-!
# SM S9. Joint shots with a separate cache for every patch

Each shot draws a tuple of fault records followed by the observations
at that depth. Distinct shots and depths share the cache. Conditional
on the cache these shots use fresh independent draws.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Draw

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {X : R → Type}
  [∀ r, DecidableEq (X r)] [∀ r, Fintype (X r)]
  {p : ∀ r, X r → ℝ} {z : ∀ r, X r} {n : ℕ}
  {D Y : Type} [DecidableEq D] [Fintype D] [Fintype Y]
  {K : D → (∀ r, X r) → Y → ℝ} {m : D → ℕ}

abbrev Shot (X : R → Type) (Y : Type) := (∀ r, X r) × Y

def law (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (K : D → (∀ r, X r) → Y → ℝ)
    (t : Cache X n) (d : D) := joint (choose p z t) (K d)

def batch (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (n : ℕ) (m : D → ℕ)
    (K : D → (∀ r, X r) → Y → ℝ) :=
  joint (cache p z n) (fun t => streams m (law p z K t))

def score (n : ℕ) (m : D → ℕ) (d : D) (f : Shot X Y → ℝ)
    (a : Cache X n × Records m (Shot X Y)) := observe m d f a.2

omit [DecidableEq D] [∀ r, Fintype (X r)] [Fintype Y] [DecidableEq R] in
theorem batch_nonneg (hp : ∀ r x, 0 ≤ p r x) (hz : ∀ r, p r (z r) < 1)
    (hk : ∀ d x y, 0 ≤ K d x y) (n : ℕ) (m : D → ℕ) (a) :
    0 ≤ batch p z n m K a := by
  refine joint_nonneg (fun t => prod_nonneg (fun r _ =>
    iid_nonneg (except_nonneg (hp r) (hz r).le) (t r))) (fun t =>
      streams_nonneg m (fun d => joint_nonneg ?_ (hk d))) a
  exact fun x => prod_nonneg fun r _ => pick_nonneg (hp r) (hz r) (t r) (x r)

omit [DecidableEq D] [Fintype D] in
theorem law_sum (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (hn : 0 < n)
    (sk : ∀ d x, ∑ y, K d x y = 1) (t : Cache X n) (d : D) :
    ∑ a, law p z K t d a = 1 :=
  joint_sum (choose_sum p z t hn) (sk d)

theorem batch_sum (sp : ∀ r, ∑ x, p r x = 1) (hz : ∀ r, p r (z r) < 1)
    (hn : 0 < n) (sk : ∀ d x, ∑ y, K d x y = 1) (m : D → ℕ) :
    ∑ a, batch p z n m K a = 1 :=
  joint_sum (cache_sum sp hz n) (fun t => streams_sum m (law_sum p z hn sk t))

theorem batch_mean (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (sk : ∀ d x, ∑ y, K d x y = 1)
    (d : D) (hm : 0 < m d) (f : Shot X Y → ℝ) :
    mean (batch p z n m K) (score n m d f) =
      mean (product p) (fun x => mean (K d x) (fun y => f (x,y))) := by
  unfold batch score
  rw [joint_mean _ _ (fun _ => observe m d f)]
  simp_rw [fun t => streams_mean (law_sum p z hn sk t) d hm f]
  refine Eq.trans ?_ (choose_mean hp sp hz hn _)
  exact congrArg (mean (cache p z n)) (funext fun t =>
    joint_mean (choose p z t) (K d) (fun x y => f (x,y)))

theorem batch_covariance (sp : ∀ r, ∑ x, p r x = 1) (hz : ∀ r, p r (z r) < 1)
    (hn : 0 < n) (sk : ∀ d x, ∑ y, K d x y = 1) {d e : D}
    (hne : d ≠ e) (hd : 0 < m d) (he : 0 < m e) (f g : Shot X Y → ℝ) :
    covariance (batch p z n m K) (score n m d f) (score n m e g) =
      covariance (cache p z n) (fun t => mean (law p z K t d) f)
        (fun t => mean (law p z K t e) g) := by
  have hs := cache_sum sp hz n
  unfold batch score
  rw [joint_covariance hs (fun t => streams_sum m (law_sum p z hn sk t))
    (fun _ => observe m d f) (fun _ => observe m e g)]
  simp_rw [fun t => streams_mean (law_sum p z hn sk t) d hd f,
    fun t => streams_mean (law_sum p z hn sk t) e he g,
    fun t => streams_cross m (law_sum p z hn sk t) hne f g]
  rw [constant_mean hs,add_zero]

theorem batch_variance (sp : ∀ r, ∑ x, p r x = 1) (hz : ∀ r, p r (z r) < 1)
    (hn : 0 < n) (sk : ∀ d x, ∑ y, K d x y = 1)
    (d : D) (hm : 0 < m d) (f : Shot X Y → ℝ) :
    variance (batch p z n m K) (score n m d f) =
      variance (cache p z n) (fun t => mean (law p z K t d) f) +
        mean (cache p z n) (fun t => variance (law p z K t d) f / m d) := by
  unfold batch score
  rw [← diagonal,joint_covariance (cache_sum sp hz n)
    (fun t => streams_sum m (law_sum p z hn sk t))
    (fun _ => observe m d f) (fun _ => observe m d f)]
  simp_rw [diagonal,fun t => streams_mean (law_sum p z hn sk t) d hm f,
    fun t => streams_variance (law_sum p z hn sk t) d hm f]

end
end Paper.RouteEstimates.Draw
