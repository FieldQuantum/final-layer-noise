import Paper.EmpiricalTV

/-!
# SM S9 and S10. Linear XEB and circuit-level uncertainty

Each reported XEB value is a product of simultaneous patch scores before
averaging across circuit instances. Its expectation factors under independence
of the patch batches. Reusing the same sampled trajectory within a batch does
not in general justify treating the individual measurements as independent.
-/

set_option autoImplicit false
namespace Paper.Empirical

open Finset Real Paper.ObservableMean
noncomputable section

variable {X : Type*} [Fintype X] {M : ℕ} {p q : X → ℝ}

/-- Linear cross-entropy benchmarking, without dividing by the self-score. -/
def xeb (n : ℕ) (p : X → ℝ) (xs : Fin M → X) : ℝ :=
  (2 : ℝ)^n / M * (∑ i, p (xs i)) - 1

omit [Fintype X] in
theorem xeb_affine (n : ℕ) (p : X → ℝ) (xs : Fin M → X) :
    xeb n p xs = (2 : ℝ)^n * empirical p xs - 1 := by
  unfold xeb empirical
  ring

/-- Any batch distribution giving the same expected arithmetic mean gives
the same XEB expectation. No independence within this batch is required. -/
theorem xeb_mean (n : ℕ) (p q : X → ℝ) (w : (Fin M → X) → ℝ)
    (sw : ∑ xs, w xs = 1)
    (hw : mean w (fun xs => empirical p xs) = mean q p) :
    mean w (xeb n p) = (2 : ℝ)^n * mean q p - 1 := by
  rw [← hw]
  unfold mean
  simp only [xeb_affine, mul_sub, mul_one, sum_sub_distrib, sw, mul_sum]
  exact congrArg (fun v : ℝ => v - 1) (sum_congr rfl fun _ _ => by ring)

theorem xeb_iid (n : ℕ) (p : X → ℝ) (sq : ∑ x, q x = 1) (hM : 0 < M) :
    mean (iid q) (fun xs : Fin M → X => xeb n p xs) = (2 : ℝ)^n * mean q p - 1 :=
  xeb_mean n p q _ (iid_sum sq M) (empirical_mean sq p hM)

/-- Product after forming the sample average separately on each patch.
In particular the input distributions may have different patch sizes. -/
theorem patch_xeb_expectation {R : Type*} [Fintype R] [DecidableEq R]
    {Ω : R → Type*} [∀ r, Fintype (Ω r)] (n m : R → ℕ) (p q : ∀ r, Ω r → ℝ)
    (w : ∀ r, (Fin (m r) → Ω r) → ℝ) (sw : ∀ r, ∑ xs, w r xs = 1)
    (hw : ∀ r, mean (w r) (fun xs => empirical (p r) xs) = mean (q r) (p r)) :
    mean (fun xs : ∀ r, Fin (m r) → Ω r => ∏ r, w r (xs r))
      (fun xs => ∏ r, xeb (n r) (p r) (xs r)) =
      ∏ r, ((2 : ℝ)^(n r) * (∑ x, q r x * p r x) - 1) := by
  rw [independent_product w (fun r => xeb (n r) (p r))]
  exact prod_congr rfl fun r _ => xeb_mean _ _ _ _ (sw r) (hw r)

theorem patch_xeb_iid {R : Type*} [Fintype R] [DecidableEq R]
    {Ω : R → Type*} [∀ r, Fintype (Ω r)] (n m : R → ℕ) (p q : ∀ r, Ω r → ℝ)
    (sq : ∀ r, ∑ x, q r x = 1) (hm : ∀ r, 0 < m r) :
    mean (fun xs : ∀ r, Fin (m r) → Ω r => ∏ r, iid (q r) (xs r))
      (fun xs => ∏ r, xeb (n r) (p r) (xs r)) =
      ∏ r, ((2 : ℝ)^(n r) * (∑ x, q r x * p r x) - 1) :=
  patch_xeb_expectation n m p q (fun r => iid (q r))
    (fun r => iid_sum (sq r) _) (fun r => empirical_mean (sq r) _ (hm r))

/-- The self-score depends on the actual collision probability. -/
theorem xeb_ideal (n : ℕ) (sp : ∑ x, p x = 1) (hM : 0 < M) :
    mean (iid p) (fun xs : Fin M → X => xeb n p xs) =
      (2 : ℝ)^n * ∑ x, p x ^ 2 - 1 := by
  rw [xeb_iid n p sp hM]
  simp only [mean, pow_two]

theorem xeb_uniform (n : ℕ) (hX : Fintype.card X = 2 ^ n)
    (sp : ∑ x, p x = 1) (hM : 0 < M) :
    mean (iid (fun _ : X => 1 / (2 : ℝ)^n))
      (fun xs : Fin M → X => xeb n p xs) = 0 := by
  have hs : (∑ _ : X, 1 / (2 : ℝ)^n) = 1 := by
    rw [sum_const, card_univ, hX, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)
  rw [xeb_iid n p hs hM, mean, ← mul_sum, sp, mul_one, mul_div_cancel₀ _ (by positivity),
    sub_self]

/-- The conditional mean-square error in the score for a product batch. -/
theorem xeb_variance (n : ℕ) (p : X → ℝ) (sq : ∑ x, q x = 1) (hM : 0 < M) :
    mean (iid q) (fun xs : Fin M → X =>
      (xeb n p xs - ((2 : ℝ)^n * mean q p - 1)) ^ 2) =
      ((2 : ℝ)^n)^2 * ((∑ x, q x * (p x - mean q p)^2) / M) := by
  rw [← empirical_variance sq p hM]
  change (∑ xs : Fin M → X, iid q xs * _) = _
  rw [mul_sum]
  refine sum_congr rfl fun xs _ => ?_
  rw [xeb_affine]
  ring

/-- Sample standard deviation divided by √M, evaluated across circuits. -/
def circuitSE (f : X → ℝ) (xs : Fin M → X) : ℝ :=
  √((∑ i, (f (xs i) - empirical f xs)^2) / (M - 1 : ℝ)) / √(M : ℝ)

omit [Fintype X] in
theorem circuitSE_sq (f : X → ℝ) (xs : Fin M → X) (hM : 1 < M) :
    circuitSE f xs ^ 2 =
      (∑ i, (f (xs i) - empirical f xs)^2) / ((M - 1 : ℝ) * M) := by
  have h : (1 : ℝ) < M := by exact_mod_cast hM
  have hv : 0 ≤ ∑ i, (f (xs i) - empirical f xs)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [circuitSE, div_pow, Real.sq_sqrt (div_nonneg hv (sub_nonneg.mpr h.le)),
    Real.sq_sqrt (by positivity), div_div]

omit [Fintype X] in
theorem batch_center (f : X → ℝ) (xs : Fin M → X) (μ : ℝ) (hM : 0 < M) :
    (∑ i, (f (xs i) - empirical f xs)^2) =
      (∑ i, (f (xs i) - μ)^2) - M * (empirical f xs - μ)^2 := by
  have h : (∑ i, f (xs i)) = M * empirical f xs :=
    (mul_div_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)).symm
  have he (i : Fin M) : (f (xs i) - empirical f xs)^2 =
      (f (xs i) - μ)^2 - f (xs i) * (2 * (empirical f xs - μ)) +
        (empirical f xs ^ 2 - μ ^ 2) := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, h]
  ring

/-- The squared error bar is an unbiased estimate of the variance of the
reported mean when the circuit instances, including their internal data, are
independent and identically distributed. -/
theorem circuitSE_unbiased (sq : ∑ x, q x = 1) (f : X → ℝ) (hM : 1 < M) :
    mean (iid q) (fun xs : Fin M → X => circuitSE f xs ^ 2) =
      mean (iid q) (fun xs : Fin M → X => (empirical f xs - mean q f)^2) := by
  have hM₀ : 0 < M := by omega
  have h : (1 : ℝ) < M := by exact_mod_cast hM
  have hn : (M : ℝ) ≠ 0 := by positivity
  have hn' : (M : ℝ) - 1 ≠ 0 := (sub_pos.mpr h).ne'
  let g := fun x => (f x - mean q f)^2
  have h₁ : (∑ xs : Fin M → X, iid q xs * ∑ i, g (xs i)) = M * mean q g := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have he (i : Fin M) : (∑ xs : Fin M → X, iid q xs * g (xs i)) = mean q g :=
      iid_coordinate sq g i
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₂ : (∑ xs : Fin M → X, iid q xs * (M * (empirical f xs - mean q f)^2)) =
      M * (mean q g / M) := by
    simp_rw [mul_left_comm (iid q _) (M : ℝ), ← mul_sum, empirical_variance sq f hM₀]
    rfl
  change (∑ xs : Fin M → X, iid q xs * (circuitSE f xs ^ 2)) =
    ∑ xs : Fin M → X, iid q xs * (empirical f xs - mean q f)^2
  simp only [fun xs : Fin M → X => circuitSE_sq f xs hM, batch_center f _ (mean q f) hM₀,
    ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib, empirical_variance sq f hM₀]
  rw [h₂]
  change ((∑ xs : Fin M → X, iid q xs * ∑ i, g (xs i)) - _) / _ = mean q g / M
  rw [h₁]
  field_simp
  ring

end
end Paper.Empirical
