import Paper.RouteEstimatesFour

/-!
# SM S9. Sampling outputs at several circuit depths

A single record contains a batch of output strings at each requested
depth. Batch sizes can vary with depth. The shot streams in this
design are conditionally independent given the trajectory. Their
marginals and conditional covariances are computed explicitly.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D]

section Coordinate

variable {Y : D → Type} [∀ d, Fintype (Y d)] {p : ∀ d, Y d → ℝ}

private def one_at (d : D) (f : Y d → ℝ) : ∀ i, Y i → ℝ :=
  Function.update (fun i => fun _ : Y i => (1:ℝ)) d f

omit [∀ d, Fintype (Y d)] in
private theorem one_value (d : D) (f : Y d → ℝ) (x : ∀ i, Y i) :
    (∏ i, one_at d f i (x i)) = f (x d) := by
  rw [prod_eq_single d]
  · simp [one_at]
  · intro i _ h
    simp [one_at,h]
  · simp

private theorem one_mean (sp : ∀ d, ∑ y, p d y = 1) (d : D) (f : Y d → ℝ) :
    (∏ i, mean (p i) (one_at d f i)) = mean (p d) f := by
  rw [prod_eq_single d]
  · simp [one_at]
  · intro i _ h
    rw [one_at,Function.update_of_ne h,constant_mean (sp i)]
  · simp

theorem product_coordinate (sp : ∀ d, ∑ y, p d y = 1) (d : D) (f : Y d → ℝ) :
    mean (product p) (fun x => f (x d)) = mean (p d) f := by
  simp_rw [← one_value d f]
  exact (independent_product p (one_at d f)).trans (one_mean sp d f)

theorem product_cross (sp : ∀ d, ∑ y, p d y = 1) {d e : D} (hne : d ≠ e)
    (f : Y d → ℝ) (g : Y e → ℝ) :
    covariance (product p) (fun x => f (x d)) (fun x => g (x e)) = 0 := by
  rw [raw_covariance (q := product p) (patch_normalized p sp),product_coordinate sp,product_coordinate sp,
    sub_eq_zero]
  have he (x : ∀ i, Y i) :
      f (x d) * g (x e) = ∏ i, one_at d f i (x i) * one_at e g i (x i) := by
    rw [prod_mul_distrib,one_value,one_value]
  simp_rw [he]
  unfold product
  rw [independent_product p (fun i y => one_at d f i y * one_at e g i y),
    ← one_mean sp d f,← one_mean sp e g,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i = d
  · have h' : i ≠ e := h ▸ hne
    simp only [one_at,Function.update_of_ne h',mul_one,constant_mean (sp i)]
  · simp only [one_at,Function.update_of_ne h,one_mul,constant_mean (sp i)]

end Coordinate

abbrev Records (m : D → ℕ) (Y : Type) := ∀ d, Fin (m d) → Y

variable {Y : Type} [Fintype Y] {p : D → Y → ℝ}

def streams (m : D → ℕ) (p : D → Y → ℝ) : Records m Y → ℝ :=
  product (fun d => iid (p d))

def observe (m : D → ℕ) (d : D) (f : Y → ℝ) (r : Records m Y) : ℝ :=
  empirical f (r d)

omit [DecidableEq D] [Fintype Y] in
theorem streams_nonneg (m : D → ℕ) (hp : ∀ d y, 0 ≤ p d y) (r : Records m Y) :
    0 ≤ streams m p r := prod_nonneg fun d _ => iid_nonneg (hp d) _

theorem streams_sum (m : D → ℕ) (sp : ∀ d, ∑ y, p d y = 1) :
    ∑ r, streams m p r = 1 :=
  patch_normalized (fun d => iid (p d)) (fun d => iid_sum (sp d) (m d))

theorem streams_mean {m : D → ℕ} (sp : ∀ d, ∑ y, p d y = 1)
    (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    mean (streams m p) (observe m d f) = mean (p d) f :=
  (product_coordinate (p := fun i => iid (p i)) (fun i => iid_sum (sp i) (m i)) d
    (empirical f)).trans (empirical_mean (sp d) f hm)

theorem streams_variance {m : D → ℕ} (sp : ∀ d, ∑ y, p d y = 1)
    (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    variance (streams m p) (observe m d f) = variance (p d) f / m d := by
  rw [variance,streams_mean sp d hm,← iid_variance (sp d) hm,variance,empirical_mean (sp d) f hm]
  exact product_coordinate (p := fun i => iid (p i)) (fun i => iid_sum (sp i) (m i)) d
    (fun r => (empirical f r - mean (p d) f)^2)

theorem streams_cross (m : D → ℕ) (sp : ∀ d, ∑ y, p d y = 1)
    {d e : D} (hne : d ≠ e) (f g : Y → ℝ) :
    covariance (streams m p) (observe m d f) (observe m e g) = 0 :=
  product_cross (p := fun i => iid (p i)) (fun i => iid_sum (sp i) (m i)) hne
    (empirical f) (empirical g)

end
end Paper.RouteEstimates
