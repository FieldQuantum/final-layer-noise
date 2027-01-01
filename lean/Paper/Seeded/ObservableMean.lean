import Paper.Seeded.MainTheorems

/-!
# Error of a bounded observable estimated from independent sampler outputs

ArXiv SM 'sm:obsprop', estimation step. For a fixed input the algorithm
draws m outcomes independently under q. It returns their empirical mean
after evaluation by g, targeting the mean of f under p. In the exact case
g = f. In the finite-precision case each value can differ by ε/2.

The product law is a finite sum over tuples. Only after bounding its
mean absolute error for each input do we integrate over the inputs.
-/

set_option autoImplicit false
namespace Paper.Seeded.ObservableMean

open Finset MeasureTheory FinalLayer

noncomputable section

variable {X : Type} [Fintype X]

/-- Probability of an ordered tuple of m independent draws. -/
def joint (q : X → ℝ) (m : ℕ) (s : Fin m → X) : ℝ :=
  ∏ i, q (s i)

omit [Fintype X] in
theorem joint_nonneg {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (m : ℕ) (s : Fin m → X) :
    0 ≤ joint q m s :=
  prod_nonneg fun i _ => hq (s i)

theorem joint_sum {q : X → ℝ} (hs : ∑ x, q x = 1) (m : ℕ) :
    ∑ s, joint q m s = 1 := by
  unfold joint
  rw [← Fintype.prod_sum (fun _ : Fin m => q)]
  simp [hs]

def empirical {m : ℕ} (g : X → ℝ) (s : Fin m → X) : ℝ :=
  (∑ i, g (s i)) / m

/-- The target uses the exact values f. The estimator may use approximations g. -/
def roundedMAE (m : ℕ) (p q f g : X → ℝ) : ℝ :=
  ∑ s, joint q m s * |empirical g s - ∑ x, p x * f x|

/-- Exact evaluation of f on each of the m sampled outcomes. -/
def mae (m : ℕ) (p q f : X → ℝ) : ℝ :=
  roundedMAE m p q f f

variable {p q f g : X → ℝ} {m : ℕ} {ε : ℝ}

/-- Averaging the first draw removes the cross term with any fixed tail sum. -/
private theorem centered_shift (hs : ∑ x, q x = 1) (f : X → ℝ) (t : ℝ) :
    let a := ∑ x, q x * f x
    ∑ x, q x * (f x - a + t)^2 = ((∑ x, q x * f x ^ 2) - a^2) + t^2 := by
  intro a
  have hx (x : X) : q x * (f x - a + t)^2 =
      q x * f x ^ 2 + q x * f x * (2*(t-a)) + q x * (t-a)^2 := by ring
  simp_rw [hx]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hs]
  unfold a
  ring

/-- Independence makes the variance of the centered sum exactly m times
the variance of a single draw. This identity also holds for m = 0. -/
theorem centered_second_moment (hs : ∑ x, q x = 1) (f : X → ℝ) (m : ℕ) :
    let a := ∑ x, q x * f x
    ∑ s, joint q m s * (∑ i, (f (s i) - a))^2 =
      m * ((∑ x, q x * f x ^ 2) - a^2) := by
  intro a
  induction m with
  | zero => simp
  | succ m ih =>
    let t := fun s : Fin m → X => ∑ i, (f (s i) - a)
    calc
      _ = ∑ s : Fin m → X, joint q m s * (∑ x, q x * (f x - a + t s)^2) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => X)),
          Fintype.sum_prod_type_right]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        let y := Fin.cons (α := fun _ : Fin (m+1) => X) x s
        change (∏ i, q (y i)) * (∑ i, (f (y i) - a))^2 = _
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [y, Fin.cons_zero, Fin.cons_succ, joint, t]
        ring
      _ = _ := by
        have hshift (s : Fin m → X) : (∑ x, q x * (f x - a + t s)^2) =
            ((∑ x, q x * f x ^ 2) - a^2) + (t s)^2 := centered_shift hs f (t s)
        simp_rw [hshift, mul_add]
        rw [sum_add_distrib, ← sum_mul, joint_sum hs]
        unfold t
        rw [ih, Nat.cast_succ]
        unfold a
        ring

/-- Squared mean absolute deviation is bounded by the second moment. -/
private theorem abs_mean_sq (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1) (f : X → ℝ) :
    (∑ x, q x * |f x|)^2 ≤ ∑ x, q x * f x ^ 2 := by
  have h := centered_shift hs (fun x => |f x|) 0
  simp only [sq_abs, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact sub_nonneg.mp (h ▸ (sum_nonneg fun x _ => mul_nonneg (hq x) (sq_nonneg _)))

/-- Sampling fluctuation with respect to the mean under q. -/
theorem statistical_sq (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) (hm : 0 < m) :
    (mae m q q f)^2 ≤ 1 / m := by
  let a := ∑ x, q x * f x
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he (s : Fin m → X) :
      empirical f s - a = (∑ i, (f (s i) - a)) / m := by
    rw [empirical, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hm'.ne']
  refine (abs_mean_sq (joint_nonneg hq m) (joint_sum hs m)
    (fun s => empirical f s - a)).trans ?_
  simp_rw [he, div_pow, ← mul_div_assoc]
  rw [← sum_div, centered_second_moment hs f m]
  have h2 : (∑ x, q x * f x ^ 2) - a^2 ≤ 1 := by
    refine (sub_le_self _ (sq_nonneg _)).trans (le_trans (sum_le_sum ?_) hs.le)
    exact fun x _ => mul_le_of_le_one_right (hq x) ((sq_le_one_iff_abs_le_one _).mpr (hf x))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm'.le)
    (sq_nonneg _)).trans_eq (by field_simp; ring)

/-- Bias from sampling q instead of p. The factor two is the convention
'FinalLayer.tv' uses for a signed difference on a finite set. -/
theorem bias (p q : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x, q x * f x) - ∑ x, p x * f x| ≤ 2 * tv p q := by
  rw [tv, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← sub_mul, abs_mul, abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

omit [Fintype X] in
/-- Averaging preserves a uniform bound on the evaluation error. -/
private theorem evaluation {η : ℝ} (hg : ∀ x, |g x - f x| ≤ η)
    (hm : 0 < m) (s : Fin m → X) :
    |empirical g s - empirical f s| ≤ η := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [empirical, empirical, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hm']
  refine div_le_of_le_mul₀ hm'.le ?_ ?_
  · exact (abs_nonneg _).trans (hg (s ⟨0,hm⟩))
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hg (s i)).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Statistical, evaluation, and distribution errors for the actual
product law of the estimator. -/
theorem pointwise {η : ℝ} (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x - f x| ≤ η)
    (he : 0 < ε) (hm : 1 / ε^2 ≤ (m : ℝ)) :
    roundedMAE m p q f g ≤ 2 * tv p q + (ε + η) := by
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hm0 : 0 < m := Nat.cast_pos.mp hm'
  have hstat : mae m q q f ≤ ε := by
    have hv : (mae m q q f)^2 ≤ ε^2 := (statistical_sq hq hs hf hm0).trans
      ((div_le_iff₀ hm').mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hm))
    nlinarith
  let a := ∑ x, q x * f x
  let b := ∑ x, p x * f x
  calc
    _ ≤ ∑ s, joint q m s * (η + |empirical f s - a| + 2 * tv p q) := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (joint_nonneg hq m s)
      refine (abs_sub_le _ a b).trans (add_le_add ?_ (bias p q hf))
      exact (abs_sub_le _ (empirical f s) _).trans (add_le_add (evaluation hg hm0 s) le_rfl)
    _ = η + mae m q q f + 2 * tv p q := by
      simp_rw [mul_add]
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
        joint_sum hs, one_mul, one_mul]
      rfl
    _ ≤ _ := by linarith

/-- Exact evaluation uses at most one tolerance unit for sampling. -/
theorem mae_bound (p : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) (he : 0 < ε) :
    mae ⌈1/ε^2⌉₊ p q f ≤ 2 * tv p q + ε := by
  simpa only [mae, add_zero] using pointwise (p := p) hq hs hf
    (g := f) (η := 0) (by simp) he (Nat.le_ceil _)

/-- Four times the sample budget permits value approximations within ε/2. -/
theorem rounded_bound (p : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) (he : 0 < ε) (hg : ∀ x, |g x - f x| ≤ ε/2) :
    roundedMAE ⌈4/ε^2⌉₊ p q f g ≤ 2 * tv p q + ε := by
  have hm : 1 / (ε/2)^2 ≤ (⌈4/ε^2⌉₊ : ℝ) := by
    rw [show 1 / (ε/2)^2 = 4/ε^2 by field_simp; ring]
    exact Nat.le_ceil _
  exact (pointwise hq hs hf hg (half_pos he) hm).trans_eq (by ring)

section Ensemble

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {p q : Ω → X → ℝ}

/-- Integrate a pointwise error bound after checking integrability of
both the TV function and the product-sample mean absolute error. -/
private theorem integrate (hp : ∀ ω x, 0 ≤ p ω x) (hps : ∀ ω, ∑ x, p ω x = 1)
    (hq : ∀ ω x, 0 ≤ q ω x) (hqs : ∀ ω, ∑ x, q ω x = 1)
    (hmp : ∀ x, Measurable fun ω => p ω x) (hmq : ∀ x, Measurable fun ω => q ω x)
    (hTV : (∫ ω, tv (p ω) (q ω) ∂μ) ≤ ε)
    (h : ∀ ω, roundedMAE m (p ω) (q ω) f g ≤ 2 * tv (p ω) (q ω) + ε) :
    let F := fun ω => roundedMAE m (p ω) (q ω) f g
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ 3 * ε := by
  intro F
  let D := fun ω => tv (p ω) (q ω)
  have hD : Measurable D := (Finset.measurable_sum _ fun x _ =>
    continuous_abs.measurable.comp ((hmp x).sub (hmq x))).div measurable_const
  have hi : Integrable D μ := by
    refine Integrable.mono' (integrable_const 1) hD.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ D ω from
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
    exact MainTheorems.tv_le_one_of_prob (hp ω) (hps ω) (hq ω) (hqs ω)
  have hF : Measurable F := by
    refine Finset.measurable_sum _ fun s _ => Measurable.mul ?_ ?_
    · exact Finset.measurable_prod _ fun i _ => hmq (s i)
    · exact continuous_abs.measurable.comp (measurable_const.sub
        (Finset.measurable_sum _ fun x _ => (hmp x).mul measurable_const))
  have hu : Integrable (fun ω => 2 * D ω + ε) μ :=
    (hi.const_mul 2).add (integrable_const _)
  have hI : Integrable F μ := by
    refine hu.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from sum_nonneg fun s _ =>
      mul_nonneg (joint_nonneg (hq ω) m s) (abs_nonneg _))]
    exact h ω
  refine ⟨hI, (integral_mono hI hu h).trans ?_⟩
  rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, measureReal_univ_eq_one, one_smul]
  change (∫ ω, D ω ∂μ) ≤ ε at hTV
  linarith

/-- ArXiv 'sm:obsprop' for exact function values, averaged over both
the input and independent algorithmic randomness at that input. -/
theorem integral_bound (hp : ∀ ω x, 0 ≤ p ω x) (hps : ∀ ω, ∑ x, p ω x = 1)
    (hq : ∀ ω x, 0 ≤ q ω x) (hqs : ∀ ω, ∑ x, q ω x = 1)
    (hmp : ∀ x, Measurable fun ω => p ω x) (hmq : ∀ x, Measurable fun ω => q ω x)
    (hf : ∀ x, |f x| ≤ 1) (he : 0 < ε) (hTV : (∫ ω, tv (p ω) (q ω) ∂μ) ≤ ε) :
    let F := fun ω => mae ⌈1/ε^2⌉₊ (p ω) (q ω) f
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ 3 * ε :=
  integrate μ hp hps hq hqs hmp hmq hTV
    (fun ω => mae_bound (p ω) (hq ω) (hqs ω) hf he)

/-- Same guarantee when every evaluation of f is within ε/2 of the
exact value. No bound on g besides this approximation is needed. -/
theorem integral_rounded_bound (hp : ∀ ω x, 0 ≤ p ω x) (hps : ∀ ω, ∑ x, p ω x = 1)
    (hq : ∀ ω x, 0 ≤ q ω x) (hqs : ∀ ω, ∑ x, q ω x = 1)
    (hmp : ∀ x, Measurable fun ω => p ω x) (hmq : ∀ x, Measurable fun ω => q ω x)
    (hf : ∀ x, |f x| ≤ 1) (he : 0 < ε) (hTV : (∫ ω, tv (p ω) (q ω) ∂μ) ≤ ε)
    {g : X → ℝ} (hg : ∀ x, |g x - f x| ≤ ε/2) :
    let F := fun ω => roundedMAE ⌈4/ε^2⌉₊ (p ω) (q ω) f g
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ 3 * ε :=
  integrate μ hp hps hq hqs hmp hmq hTV
    (fun ω => rounded_bound (p ω) (hq ω) (hqs ω) hf he hg)

end Ensemble

end
end Paper.Seeded.ObservableMean
