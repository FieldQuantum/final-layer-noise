import Paper.ReadoutSeeds

/-! Estimation in SM S7. Conditional on a circuit, a batch of M independent
strings has product mass. All expectations over a batch are finite sums. -/
set_option autoImplicit false

namespace Paper.ObservableMean
open Finset Real MeasureTheory FinalLayer
noncomputable section

variable {X : Type*} [Fintype X] {p q f : X → ℝ} {M : ℕ}

def mean (q f : X → ℝ) : ℝ := ∑ x, q x * f x

def iid (q : X → ℝ) (xs : Fin M → X) : ℝ := ∏ i, q (xs i)

def empirical (f : X → ℝ) (xs : Fin M → X) : ℝ := (∑ i, f (xs i)) / M

/-- Rounding the function values changes the estimator, but the desired
quantity is still the expectation of the original function f. -/
def roundedMAE (p q f g : X → ℝ) (M : ℕ) : ℝ :=
  ∑ xs : Fin M → X, iid q xs * |empirical g xs - mean p f|

def mae (p q f : X → ℝ) (M : ℕ) : ℝ :=
  ∑ xs : Fin M → X, iid q xs * |empirical f xs - mean p f|

theorem iid_sum (hq : ∑ x, q x = 1) (M : ℕ) :
    ∑ xs : Fin M → X, iid q xs = 1 := by
  rw [show (∑ xs : Fin M → X, iid q xs) = (∑ x, q x)^M from (Fintype.sum_pow q M).symm,
    hq, one_pow]

omit [Fintype X] in
theorem iid_nonneg (hn : ∀ x, 0 ≤ q x) (xs : Fin M → X) : 0 ≤ iid q xs :=
  prod_nonneg fun _ _ => hn _

theorem bias (p q : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |mean q f - mean p f| ≤ 2 * tv p q := by
  rw [abs_sub_comm, mean, mean, ← sum_sub_distrib, tv, mul_div_cancel₀ _ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

private theorem centered (hq : ∑ x, q x = 1) (f : X → ℝ) :
    ∑ x, q x * (f x - mean q f) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul, mean, sub_self]

private theorem shifted (hq : ∑ x, q x = 1) (f : X → ℝ) (t : ℝ) :
    ∑ x, q x * (f x - mean q f + t)^2 =
      (∑ x, q x * (f x - mean q f)^2) + t^2 := by
  have he (x : X) : q x * (f x - mean q f + t)^2 =
      q x * (f x - mean q f)^2 + q x * (f x - mean q f) * (2*t) + q x * t^2 := by ring
  simp only [he, sum_add_distrib, ← sum_mul, centered hq f, zero_mul, add_zero, hq, one_mul]

/-- A new independent observation adds exactly one copy of the variance. -/
theorem sum_variance (hq : ∑ x, q x = 1) (f : X → ℝ) (M : ℕ) :
    ∑ xs : Fin M → X, iid q xs * (∑ i, (f (xs i) - mean q f))^2 =
      M * ∑ x, q x * (f x - mean q f)^2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (M+1) => X)),
      Fintype.sum_prod_type, sum_comm]
    let v := ∑ x, q x * (f x - mean q f)^2
    let t := fun xs : Fin M → X => ∑ i, (f (xs i) - mean q f)
    calc
      _ = ∑ xs : Fin M → X, iid q xs * (v + (t xs)^2) := by
        refine sum_congr rfl fun xs _ => ?_
        rw [show v + (t xs)^2 = _ from (shifted hq f (t xs)).symm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [Fin.consEquiv_apply, iid, Fin.prod_univ_succ, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ, t]
        ring
      _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, iid_sum hq, one_mul, t, ih,
          Nat.cast_succ, v]
        ring

theorem variance_le_one (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) : ∑ x, q x * (f x - mean q f)^2 ≤ 1 := by
  have h := shifted hq f (mean q f)
  simp only [sub_add_cancel] at h
  have h' : ∑ x, q x * (f x)^2 ≤ 1 := by
    refine (sum_le_sum fun x _ => mul_le_of_le_one_right (hn x) ?_).trans hq.le
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf x)
  linarith [sq_nonneg (mean q f)]


theorem empirical_variance (hq : ∑ x, q x = 1) (f : X → ℝ) (hM : 0 < M) :
    ∑ xs : Fin M → X, iid q xs * (empirical f xs - mean q f)^2 =
      (∑ x, q x * (f x - mean q f)^2) / M := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have he (xs : Fin M → X) : empirical f xs - mean q f =
      (∑ i, (f (xs i) - mean q f)) / M := by
    rw [empirical, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [he, div_pow, ← mul_div_assoc, ← sum_div, sum_variance hq]
  field_simp
  ring

private theorem abs_mean_le (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1) (f : X → ℝ) :
    (∑ x, q x * |f x|)^2 ≤ ∑ x, q x * (f x)^2 := by
  let a := fun x => |f x|
  have h := shifted hq a (mean q a)
  simp only [sub_add_cancel, a, sq_abs] at h
  rw [h]
  exact le_add_of_nonneg_left (sum_nonneg fun x _ => mul_nonneg (hn _) (sq_nonneg _))

theorem statistical (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) (hM : 0 < M) : mae q q f M ≤ 1 / √(M : ℝ) := by
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
  apply Real.le_sqrt_of_sq_le
  refine (abs_mean_le (iid_nonneg hn) (iid_sum hq M)
    (fun xs => empirical f xs - mean q f)).trans ?_
  rw [empirical_variance hq f hM]
  exact div_le_div_of_nonneg_right (variance_le_one hn hq hf) (by positivity)

/-- Conditional on one circuit. Only the sampler law needs normalization. -/
theorem mae_bound (p : X → ℝ) (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1)
    (hf : ∀ x, |f x| ≤ 1) (hM : 0 < M) :
    mae p q f M ≤ 2 * tv p q + 1 / √(M : ℝ) := by
  calc
    _ ≤ ∑ xs : Fin M → X, iid q xs *
        (|mean q f - mean p f| + |empirical f xs - mean q f|) := by
      refine sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hn xs)
      rw [add_comm]
      exact abs_sub_le _ _ _
    _ = |mean q f - mean p f| + mae q q f M := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, iid_sum hq, one_mul, mae]
    _ ≤ _ := add_le_add (bias p q hf) (statistical hn hq hf hM)

theorem sample_count {ε : ℝ} (hε : 0 < ε) (hM : 1 / ε^2 ≤ (M : ℝ)) :
    0 < M ∧ 1 / √(M : ℝ) ≤ ε := by
  have h : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_le_left hε.le,
    div_le_iff₀ h, mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp hM


variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → X → ℝ}

theorem measurable_roundedMAE (hp : ∀ x, Measurable fun a => P a x)
    (hq : ∀ x, Measurable fun a => Q a x) (f g : X → ℝ) (M : ℕ) :
    Measurable fun a => roundedMAE (P a) (Q a) f g M := by
  unfold roundedMAE iid mean
  exact Finset.measurable_sum _ fun xs _ =>
    (Finset.measurable_prod _ fun i _ => hq (xs i)).mul
      (continuous_abs.measurable.comp (measurable_const.sub
        (Finset.measurable_sum _ fun x _ => (hp x).mul measurable_const)))

theorem measurable_mae (hp : ∀ x, Measurable fun a => P a x)
    (hq : ∀ x, Measurable fun a => Q a x) (f : X → ℝ) (M : ℕ) :
    Measurable fun a => mae (P a) (Q a) f M :=
  measurable_roundedMAE hp hq f f M

/-- Average over circuits only after taking the conditional expected error. -/
theorem integral_mae_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : ∀ x, Measurable fun a => P a x) (hQ : ∀ x, Measurable fun a => Q a x)
    (hn : ∀ a x, 0 ≤ Q a x) (hq : ∀ a, ∑ x, Q a x = 1)
    (hf : ∀ x, |f x| ≤ 1) (hM : 0 < M)
    (hi : Integrable (fun a => tv (P a) (Q a)) μ) :
    Integrable (fun a => mae (P a) (Q a) f M) μ ∧
      (∫ a, mae (P a) (Q a) f M ∂μ) ≤
        2 * (∫ a, tv (P a) (Q a) ∂μ) + 1 / √(M : ℝ) := by
  have hd : Integrable (fun a => 2 * tv (P a) (Q a) + 1 / √(M : ℝ)) μ :=
    (hi.const_mul 2).add (integrable_const _)
  have he (a) := mae_bound (P a) (hn a) (hq a) hf hM
  have hI : Integrable (fun a => mae (P a) (Q a) f M) μ := by
    apply hd.mono' (measurable_mae hp hQ f M).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun a => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ mae (P a) (Q a) f M from
      sum_nonneg fun xs _ => mul_nonneg (iid_nonneg (hn a) xs) (abs_nonneg _))]
    exact he a
  refine ⟨hI, (integral_mono hI hd he).trans ?_⟩
  rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul]
  simp

/-- The S7 accuracy allocation for any ensemble with expected TV at most ε. -/
theorem estimation {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : ∀ x, Measurable fun a => P a x) (hQ : ∀ x, Measurable fun a => Q a x)
    (hn : ∀ a x, 0 ≤ Q a x) (hq : ∀ a, ∑ x, Q a x = 1)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hi : Integrable (fun a => tv (P a) (Q a)) μ)
    (ht : (∫ a, tv (P a) (Q a) ∂μ) ≤ ε) :
    let m := ⌈1 / ε^2⌉₊
    Integrable (fun a => mae (P a) (Q a) f m) μ ∧
      (∫ a, mae (P a) (Q a) f m ∂μ) ≤ 3 * ε := by
  intro m
  obtain ⟨hM, hs⟩ := sample_count hε (Nat.le_ceil (1 / ε^2))
  obtain ⟨hI, h⟩ := integral_mae_bound hp hQ hn hq hf hM hi
  exact ⟨hI, h.trans (by linarith)⟩


omit [Fintype X] in
theorem empirical_rounding {δ : ℝ} {g : X → ℝ} (hg : ∀ x, |g x - f x| ≤ δ)
    (hM : 0 < M) (xs : Fin M → X) : |empirical g xs - empirical f xs| ≤ δ := by
  rw [empirical, empirical, ← sub_div, abs_div, abs_of_nonneg (show 0 ≤ (M : ℝ) by positivity),
    div_le_iff₀ (by positivity : 0 < (M : ℝ)), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hg (xs i)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem rounded_bound (p : X → ℝ) (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1)
    {δ : ℝ} {g : X → ℝ} (hg : ∀ x, |g x - f x| ≤ δ) (hM : 0 < M) :
    roundedMAE p q f g M ≤ mae p q f M + δ := by
  calc
    _ ≤ ∑ xs : Fin M → X, iid q xs * (|empirical f xs - mean p f| + δ) := by
      refine sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hn xs)
      rw [add_comm]
      exact (abs_sub_le _ (empirical f xs) _).trans
        (add_le_add (empirical_rounding hg hM xs) le_rfl)
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, iid_sum hq, one_mul, mae]

/-- S7 with uniform error at most ε/2 in the supplied function values. -/
theorem rounded_estimation {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : ∀ x, Measurable fun a => P a x) (hQ : ∀ x, Measurable fun a => Q a x)
    (hn : ∀ a x, 0 ≤ Q a x) (hq : ∀ a, ∑ x, Q a x = 1)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {g : X → ℝ} (hg : ∀ x, |g x - f x| ≤ ε / 2)
    (hi : Integrable (fun a => tv (P a) (Q a)) μ)
    (ht : (∫ a, tv (P a) (Q a) ∂μ) ≤ ε) :
    let m := ⌈4 / ε^2⌉₊
    Integrable (fun a => roundedMAE (P a) (Q a) f g m) μ ∧
      (∫ a, roundedMAE (P a) (Q a) f g m ∂μ) ≤ 3 * ε := by
  intro m
  have hc : 1 / (ε/2)^2 ≤ (m : ℝ) := by
    rw [show 1 / (ε/2)^2 = 4 / ε^2 by field_simp; ring]
    exact Nat.le_ceil _
  obtain ⟨hM, hs⟩ := sample_count (half_pos hε) hc
  obtain ⟨hI, he⟩ := integral_mae_bound hp hQ hn hq hf hM hi
  have hd : Integrable (fun a => mae (P a) (Q a) f m + ε/2) μ :=
    hI.add (integrable_const _)
  have hr (a) := rounded_bound (P a) (hn a) (hq a) hg hM
  have hm := measurable_roundedMAE hp hQ f g m
  have hJ : Integrable (fun a => roundedMAE (P a) (Q a) f g m) μ := by
    apply hd.mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun a => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ roundedMAE (P a) (Q a) f g m from
      sum_nonneg fun xs _ => mul_nonneg (iid_nonneg (hn a) xs) (abs_nonneg _))]
    exact hr a
  refine ⟨hJ, (integral_mono hJ hd hr).trans ?_⟩
  rw [integral_add hI (integrable_const _), show (∫ _ : Ω, ε / 2 ∂μ) = ε / 2 by simp]
  linarith

open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.FinitePrecision Paper.GatePrecision
open Paper.IntegerQuery Paper.AdaptiveWindow Paper.SpecialUnitary

variable {L d : ℕ}

theorem law_sum (N : QubitChannel) (w b : ℕ) (U : Gates L d) :
    ∑ x, ReadoutSeeds.law N w b U x = 1 := by
  unfold ReadoutSeeds.law
  rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  rw [filter_true_of_mem (fun _ _ => mem_univ _), card_univ, ReadoutSeeds.seed_card]
  exact div_self (by positivity)

theorem measurable_law (N : QubitChannel) (w b : ℕ) (x : Site L → Bool) :
    Measurable (fun U : Gates L d => ReadoutSeeds.law N w b U x) := by
  have hm : Measurable (Paper.FinitePrecision.rotated (L := L) (d := d) N) := by
    unfold Paper.FinitePrecision.rotated
    by_cases h : 2 ≤ L ∧ 2 ≤ d
    · simp only [dif_pos h]
      exact measurable_pi_lambda _ fun k => (measurable_pi_apply k).const_mul _
    · simp only [dif_neg h]
      exact measurable_id
  simp only [ReadoutSeeds.law_eq, Readout.channel, fill, push]
  refine Finset.measurable_sum _ fun S _ => measurable_const.mul
    (Finset.measurable_sum _ fun z _ => Measurable.mul ?_ measurable_const)
  simp only [seedLaw_eq]
  exact (measurable_rule _ _ _ _ _).comp hm

theorem measurable_target (N : QubitChannel) (x : Site L → Bool) :
    Measurable (fun U => noisyBorn N (circuitState L d U) x) := by
  unfold noisyBorn
  exact Complex.continuous_re.measurable.comp
    (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
      ((Complex.continuous_conj.measurable.comp (continuous_circuitState L d a).measurable).mul
        measurable_const).mul (continuous_circuitState L d c).measurable)

/-- The fixed-channel integer sampler has mean TV at most 3ε/4 under its
original rate condition. With exact f this gives expected error at most 5ε/2. -/
theorem channel_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ) (f : (Site L → Bool) → ℝ),
        2 ≤ L → 0 < ε → ε ≤ 1 → (∀ x, |f x| ≤ 1) →
        let z := K * log (↑(L*L) / (ε/2))
        let w := window L z
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let m := ⌈1 / ε^2⌉₊
        let err := fun A : SpecialGates L d =>
          mae (noisyBorn N (circuitState L d (embed A))) (ReadoutSeeds.law N w b (embed A)) f m
        z ≤ ↑(L*L) * gammaEff N →
        Integrable err μ ∧ (∫ A, err A ∂μ) ≤ 5*ε/2 := by
  obtain ⟨d₀, h16, h⟩ := ReadoutSeeds.channel_bound
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hh⟩ := h d hd
  refine ⟨K, hK, ?_⟩
  intro L N ε f hL hε hε' hf z w b μ m err hr
  obtain ⟨hi, ht⟩ := hh L N ε hL hε hε' hr
  obtain ⟨hM, hs⟩ := sample_count hε (Nat.le_ceil (1 / ε^2))
  let P := fun A : SpecialGates L d => noisyBorn N (circuitState L d (embed A))
  let Q := fun A : SpecialGates L d => ReadoutSeeds.law N w b (embed A)
  have hn (A) (x) : 0 ≤ Q A x := by unfold Q ReadoutSeeds.law; positivity
  obtain ⟨hI, he⟩ := integral_mae_bound (P := P) (Q := Q) (μ := μ)
    (fun x => (measurable_target N x).comp measurable_embed)
    (fun x => (measurable_law N w b x).comp measurable_embed)
    hn (fun A => law_sum N w b (embed A)) hf hM hi
  refine ⟨hI, he.trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)) hs).trans
    (by linarith)

end
end Paper.ObservableMean
