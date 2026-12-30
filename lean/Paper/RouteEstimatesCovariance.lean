import Paper.EmpiricalSharing

/-!
# SM S9. Covariance within and between shared fault records

A draw consists of a fault record followed by sampled output data.
The law of the latter may depend on the former. All laws here are
finite. Conditional covariance allows the sampled output data to be
coupled across depths.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {q : X → ℝ} {K : X → Y → ℝ}

def joint (q : X → ℝ) (K : X → Y → ℝ) (p : X × Y) := q p.1 * K p.1 p.2

omit [Fintype X] [Fintype Y] in
theorem joint_nonneg (hq : ∀ x, 0 ≤ q x) (hk : ∀ x y, 0 ≤ K x y) (p : X × Y) :
    0 ≤ joint q K p := mul_nonneg (hq _) (hk _ _)

theorem joint_sum (sq : ∑ x, q x = 1) (sk : ∀ x, ∑ y, K x y = 1) :
    ∑ p, joint q K p = 1 := by
  simp only [Fintype.sum_prod_type,joint,← mul_sum,sk,mul_one,sq]

theorem joint_mean (q : X → ℝ) (K : X → Y → ℝ) (f : X → Y → ℝ) :
    mean (joint q K) (fun p => f p.1 p.2) = mean q (fun x => mean (K x) (f x)) := by
  simp only [mean,Fintype.sum_prod_type,joint,mul_assoc,← mul_sum]

theorem raw_covariance (sq : ∑ x, q x = 1) (f g : X → ℝ) :
    covariance q f g = mean q (fun x => f x * g x) - mean q f * mean q g := by
  have h (x) : q x * ((f x - mean q f) * (g x - mean q g)) =
      q x * (f x * g x) - q x * f x * mean q g -
        q x * g x * mean q f + q x * (mean q f * mean q g) := by ring
  rw [covariance,mean]
  simp only [h,sum_add_distrib,sum_sub_distrib,← sum_mul,sq,one_mul]
  unfold mean
  ring

theorem joint_covariance (sq : ∑ x, q x = 1) (sk : ∀ x, ∑ y, K x y = 1)
    (f g : X → Y → ℝ) :
    covariance (joint q K) (fun p => f p.1 p.2) (fun p => g p.1 p.2) =
      covariance q (fun x => mean (K x) (f x)) (fun x => mean (K x) (g x)) +
        mean q (fun x => covariance (K x) (f x) (g x)) := by
  rw [raw_covariance (joint_sum sq sk),joint_mean q K (fun x y => f x y * g x y),
    joint_mean,joint_mean,raw_covariance sq]
  simp_rw [fun x => raw_covariance (sk x) (f x) (g x)]
  simp only [mean,mul_sub,sum_sub_distrib]
  ring

omit [Fintype Y] in
theorem diagonal (q f : X → ℝ) : covariance q f f = variance q f := by
  simp only [covariance,variance,sq]

omit [Fintype Y] in
theorem variance_add (q f g : X → ℝ) :
    variance q (fun x => f x + g x) =
      variance q f + variance q g + 2 * covariance q f g := by
  have he : mean q (fun x => f x + g x) = mean q f + mean q g := by
    simp only [mean,mul_add,sum_add_distrib]
  unfold variance covariance
  rw [he]
  simp only [mean,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_add_distrib]
  ring

omit [Fintype Y] in
theorem iid_variance {M : ℕ} (sq : ∑ x, q x = 1) (hm : 0 < M) (f : X → ℝ) :
    variance (iid q) (fun r : Fin M → X => empirical f r) = variance q f / M := by
  rw [variance,empirical_mean sq f hm]
  exact empirical_variance sq f hm

omit [Fintype Y] in
theorem iid_covariance {M : ℕ} (sq : ∑ x, q x = 1) (hm : 0 < M) (f g : X → ℝ) :
    covariance (iid q) (fun r : Fin M → X => empirical f r) (empirical g) =
      covariance q f g / M := by
  have he : (fun r : Fin M → X => empirical (fun x => f x + g x) r) =
      fun r => empirical f r + empirical g r := by
    ext r
    simp only [empirical,sum_add_distrib,add_div]
  have h := iid_variance sq hm (fun x => f x + g x)
  rw [he,variance_add,iid_variance sq hm,iid_variance sq hm,variance_add,add_div,add_div,
    mul_div_assoc] at h
  linarith

end
end Paper.RouteEstimates
