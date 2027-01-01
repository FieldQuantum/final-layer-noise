import Paper.EmpiricalConditional

/-!
# SM S9. Sharing fault trajectories

Expectation is linear without an independence assumption. A shared noise
record can leave a between-record variance even with arbitrarily many
inner draws. The covariance identity applies to general shared prefixes.
The extra conditional iid bound is only for a sampler with that structure.
-/

set_option autoImplicit false
namespace Paper.Empirical.Sharing
open Finset Paper.ObservableMean FinalLayer
noncomputable section

variable {Ω X : Type} [Fintype Ω] [Fintype X] {w : Ω → ℝ} {M : ℕ}

def variance (u : Ω → ℝ) (f : Ω → ℝ) :=
  mean u (fun a => (f a - mean u f)^2)

def covariance (u : Ω → ℝ) (f g : Ω → ℝ) :=
  mean u (fun a => (f a - mean u f) * (g a - mean u g))

theorem batch_covariance (u : Ω → ℝ) (f : Fin M → Ω → ℝ) :
    variance u (fun a => (∑ i, f i a) / M) =
      (∑ i, ∑ j, covariance u (f i) (f j)) / (M : ℝ)^2 := by
  have he : mean u (fun a => (∑ i, f i a) / M) = (∑ i, mean u (f i)) / M := by
    simp only [mean,← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
  rw [variance,he]
  have h (a : Ω) : ((∑ i, f i a) / (M : ℝ) - (∑ i, mean u (f i)) / M)^2 =
      (∑ i, ∑ j, (f i a - mean u (f i)) * (f j a - mean u (f j))) / (M : ℝ)^2 := by
    rw [← sub_div, ← sum_sub_distrib, div_pow, pow_two (∑ _, _), sum_mul_sum]
  simp_rw [h]
  simp only [mean,← mul_div_assoc,← sum_div,mul_sum,covariance]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem shifted {q : X → ℝ} (sq : ∑ x, q x = 1) (f : X → ℝ) (c : ℝ) :
    mean q (fun x => (f x - c)^2) = variance q f + (mean q f - c)^2 := by
  have he (x) : q x * (f x-c)^2 =
      q x * (f x-mean q f)^2 + q x * f x * (2*(mean q f-c)) +
        q x * (c^2 - mean q f ^ 2) := by ring
  rw [variance]
  change (∑ x, q x * (f x-c)^2) = (∑ x, q x * (f x-mean q f)^2) + _
  simp only [he,sum_add_distrib,← sum_mul,sq,one_mul]
  unfold mean
  ring

theorem total_variance (u : Ω → ℝ) (q : Ω → X → ℝ)
    (sq : ∀ a, ∑ x, q a x = 1) (f : Ω → X → ℝ) :
    let m := fun a => mean (q a) (f a)
    mean u (fun a => mean (q a) (fun x => (f a x - mean u m)^2)) =
      variance u m + mean u (fun a => variance (q a) (f a)) := by
  intro m
  simp_rw [fun a => shifted (sq a) (f a)]
  simp only [variance,mean,mul_add,sum_add_distrib]
  rw [add_comm]
  rfl

/-- A shared fair bit is an example where the samples have the correct
marginals and increasing the number of copies does not reduce uncertainty. -/
theorem repeated_bit (h : 0 < M) :
    variance (fun _ : Bool => 1/2)
      (fun b => (∑ _i : Fin M, if b then (1 : ℝ) else 0)/M) = 1/4 := by
  have hn : (M : ℝ) ≠ 0 := by positivity
  norm_num [variance,mean,Fintype.sum_bool,hn]

theorem inner_likelihood {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (hm : 0 < M) (c : ℝ) :
    mean (iid q) (fun xs : Fin M → X => (empirical (shortfall p q) xs - c)^2) ≤
      1/(4*M) + (tv p q - c)^2 := by
  obtain ⟨he,hv⟩ := likelihood_batch hp hq sp sq hm
  rw [shifted (iid_sum sq M) (empirical (shortfall p q)) c,variance,he]
  exact add_le_add hv le_rfl

/-- Conditional proposals may have different supports for different
noise records. The between-record term is retained. -/
theorem shared_likelihood {Y : Ω → Type} [∀ a, Fintype (Y a)]
    (hw : ∀ a, 0 ≤ w a) (sw : ∑ a, w a = 1)
    (P Q : ∀ a, Y a → ℝ) (hp : ∀ a x, 0 ≤ P a x) (hq : ∀ a x, 0 ≤ Q a x)
    (sp : ∀ a, ∑ x, P a x = 1) (sq : ∀ a, ∑ x, Q a x = 1) (hm : 0 < M) :
    let d := fun a => tv (P a) (Q a)
    let s := fun a => shortfall (P a) (Q a)
    mean w (fun a => mean (iid (Q a)) (fun xs : Fin M → Y a => empirical (s a) xs)) =
      mean w d ∧
    mean w (fun a => mean (iid (Q a)) (fun xs : Fin M → Y a =>
      (empirical (s a) xs - mean w d)^2)) ≤ 1/(4*M) + variance w d := by
  intro d s
  constructor
  · exact congrArg (mean w) (funext fun a => (likelihood_batch (hp a) (hq a) (sp a) (sq a) hm).1)
  · calc
      _ ≤ mean w (fun a => 1/(4*M) + (d a - mean w d)^2) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (inner_likelihood (hp a) (hq a) (sp a) (sq a) hm (mean w d)) (hw a)
      _ = _ := by simp only [mean,variance,mul_add,sum_add_distrib,← sum_mul,sw,one_mul]

end
end Paper.Empirical.Sharing
