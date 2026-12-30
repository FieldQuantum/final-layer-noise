import Paper.ObservableMean

/-!
# SM S9. Conditional likelihood estimates, mixing and trajectory reuse

The estimates are functions of finite joint laws. No positive lower bound on a
string probability is used. Sampling with a common marginal suffices for the
mean identity. We use a product law only in the variance calculation.
-/

set_option autoImplicit false

namespace Paper.Empirical

open Finset FinalLayer Paper.ObservableMean
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {p q f : X → ℝ} {M : ℕ}

/-- Factorization of an expectation over independent patches. The state and
the number of samples may differ from one patch to the next. -/
theorem independent_product {R : Type*} [Fintype R] [DecidableEq R]
    {Ω : R → Type*} [∀ r, Fintype (Ω r)] (w g : ∀ r, Ω r → ℝ) :
    mean (fun x : ∀ r, Ω r => ∏ r, w r (x r)) (fun x => ∏ r, g r (x r)) =
      ∏ r, mean (w r) (g r) := by
  unfold mean
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun r z => w r z * g r z)).symm

/-- An individual observation in a product batch has the prescribed law. -/
theorem iid_coordinate (hq : ∑ x, q x = 1) (f : X → ℝ) (j : Fin M) :
    mean (iid q) (fun xs : Fin M → X => f (xs j)) = mean q f := by
  let g (i : Fin M) (x : X) := if i = j then f x else 1
  have e (xs : Fin M → X) : f (xs j) = ∏ i, g i (xs i) := by simp [g]
  simp_rw [e]
  unfold iid
  rw [independent_product (fun _ => q) g]
  rw [prod_eq_single j]
  · simp [g]
  · intro i _ hne
    simp [g, hne, mean, hq]
  · simp

/-- Sharing faults, masks or circuit prefixes can correlate the estimates.
Linearity still gives the same expectation if every draw has the target
marginal expectation. -/
theorem average_marginals {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (score : Fin M → Ω → ℝ) {μ : ℝ} (hM : 0 < M)
    (h : ∀ i, mean w (score i) = μ) :
    mean w (fun z => (∑ i, score i z) / M) = μ := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold mean at *
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hM'

theorem empirical_mean (hq : ∑ x, q x = 1) (f : X → ℝ) (hM : 0 < M) :
    mean (iid q) (fun xs : Fin M → X => empirical f xs) = mean q f :=
  average_marginals (iid q) (fun i xs => f (xs i)) hM (iid_coordinate hq f)

/-- The value at a zero of q is immaterial. In particular absolute continuity
of the exact law p with respect to the proposal q is unnecessary. -/
def shortfall (p q : X → ℝ) (x : X) : ℝ := max 0 (1 - p x / q x)

omit [Fintype X] in
theorem shortfall_range (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : X) :
    shortfall p q x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (hp x) (hq x)))⟩

omit [Fintype X] in
theorem weighted_shortfall (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : X) :
    q x * shortfall p q x = (|p x - q x| + q x - p x) / 2 := by
  rcases (hq x).eq_or_lt with hz | hz
  · rw [← hz, zero_mul, sub_zero, abs_of_nonneg (hp x)]
    ring
  unfold shortfall
  rw [mul_max_of_nonneg _ _ hz.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hz.ne']
  rcases le_total (p x) (q x) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The positive-part likelihood formula of S9, including disjoint support. -/
theorem likelihood_tv (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) :
    mean q (shortfall p q) = tv p q := by
  simp only [mean, weighted_shortfall hp hq, ← sum_div, sum_sub_distrib, sum_add_distrib,
    sp, sq, add_sub_cancel_right, tv]

omit [Fintype X] [Fintype Y] in
/-- Cancellation of a common replacement mass at every sampled point. -/
theorem shortfall_fill (p q : X → ℝ) (b : Y → ℝ) (z : X × Y)
    (h : q z.1 * b z.2 ≠ 0) :
    shortfall (fun x : X × Y => p x.1 * b x.2) (fun x => q x.1 * b x.2) z =
      shortfall p q z.1 := by
  unfold shortfall
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h)]

/-- A batch of independent proposals gives the conditional TV in expectation.
The mean squared sampling error is at most 1/(4M). This statement makes no
such variance claim when several draws share a random fault trajectory. -/
theorem likelihood_batch (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (hM : 0 < M) :
    mean (iid q) (fun xs : Fin M → X => empirical (shortfall p q) xs) = tv p q ∧
    mean (iid q) (fun xs : Fin M → X => (empirical (shortfall p q) xs - tv p q)^2)
      ≤ 1 / (4 * M) := by
  rw [← likelihood_tv hp hq sp sq]
  refine ⟨empirical_mean sq _ hM, ?_⟩
  let g := shortfall p q
  let μ := mean q g
  have h₂ : (∑ x, q x * (g x)^2) ≤ μ := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hq x)
    have hx := shortfall_range hp hq x
    exact pow_two (g x) ▸ mul_le_of_le_one_right hx.1 hx.2
  have hvar : (∑ x, q x * (g x - μ)^2) ≤ 1 / 4 := by
    have he (x : X) : q x * (g x - μ)^2 =
        q x * (g x)^2 - q x * g x * (2 * μ) + q x * μ^2 := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, sq, one_mul]
    change (∑ x, q x * g x ^ 2) - μ * (2 * μ) + μ ^ 2 ≤ 1 / 4
    linarith [sq_nonneg (μ - 1 / 2)]
  change (∑ xs : Fin M → X, iid q xs * (empirical g xs - mean q g)^2) ≤ _
  rw [empirical_variance sq _ hM, ← div_div]
  exact div_le_div_of_nonneg_right hvar (by positivity)

/-- With one shared source of noise per draw, the mean of the likelihood
estimate bounds TV after mixing. The retained index type may depend on both
the faults and the mask. K need only be a common stochastic channel. -/
theorem likelihood_mixture {Ω : Type*} [Fintype Ω] {Z : Ω → Type*}
    [∀ a, Fintype (Z a)] {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    (P Q : ∀ a, Z a → ℝ) (hp : ∀ a z, 0 ≤ P a z) (hq : ∀ a z, 0 ≤ Q a z)
    (sp : ∀ a, ∑ z, P a z = 1) (sq : ∀ a, ∑ z, Q a z = 1)
    (K : ∀ a, Z a → Y → ℝ) (hK : ∀ a, Stochastic (K a)) :
    tv (push w (fun a => push (P a) (K a))) (push w (fun a => push (Q a) (K a))) ≤
      mean w (fun a => mean (Q a) (shortfall (P a) (Q a))) := by
  have h (a : Ω) := likelihood_tv (hp a) (hq a) (sp a) (sq a)
  simp_rw [h]
  exact tv_readout hw P Q K hK

section Patches

variable {R : Type*} [Fintype R] [DecidableEq R] {A B : R → Type*}
  [∀ r, Fintype (A r)] [∀ r, Fintype (B r)]

omit [∀ r, Fintype (A r)] in
/-- Summing out all missing patch outcomes from a tensor-product Born law.
A r indexes retained outcomes and B r the missing ones, separately per patch. -/
theorem patch_marginal (ψ : ∀ r, A r → B r → ℂ) (x : ∀ r, A r) :
    (∑ y : ∀ r, B r, ‖∏ r, ψ r (x r) (y r)‖ ^ 2) =
      ∏ r, ∑ y, ‖ψ r (x r) y‖ ^ 2 := by
  simp_rw [norm_prod, ← prod_pow]
  exact (Fintype.prod_sum (fun r y => ‖ψ r (x r) y‖ ^ 2)).symm

theorem patch_normalized (P : ∀ r, A r → ℝ) (s : ∀ r, ∑ x, P r x = 1) :
    (∑ x : ∀ r, A r, ∏ r, P r (x r)) = 1 := by
  rw [← Fintype.prod_sum P]
  simp [s]

/-- The estimator uses the ratio of *joint* retained laws. It does not add
or multiply the individual patch TV scores. -/
theorem patch_likelihood (ψ : ∀ r, A r → B r → ℂ)
    (hψ : ∀ r, ∑ x, ∑ y, ‖ψ r x y‖ ^ 2 = 1)
    (Q : ∀ r, A r → ℝ) (hq : ∀ r x, 0 ≤ Q r x) (sq : ∀ r, ∑ x, Q r x = 1) :
    let p := fun x : ∀ r, A r => ∑ y : ∀ r, B r, ‖∏ r, ψ r (x r) (y r)‖ ^ 2
    let q := fun x : ∀ r, A r => ∏ r, Q r (x r)
    mean q (fun x => max 0 (1 - (∏ r, ∑ y, ‖ψ r (x r) y‖ ^ 2) / q x)) = tv p q := by
  intro p q
  have he (x) : (∏ r, ∑ y, ‖ψ r (x r) y‖ ^ 2) = p x := (patch_marginal ψ x).symm
  simp_rw [he]
  have sp : ∑ x, p x = 1 := by
    simp_rw [← he]
    exact patch_normalized (fun r x => ∑ y, ‖ψ r x y‖ ^ 2) hψ
  exact likelihood_tv (p := p) (q := q)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => prod_nonneg fun _ _ => hq _ _) sp (patch_normalized Q sq)

end Patches

/-- Split off a known contribution such as the no-fault trajectories or
a larger set of probability-preserving faults. This identity still holds
when the complement has zero weight. -/
theorem stratified_mean [DecidableEq X] (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1)
    (A : Finset X) (f : X → ℝ) (c : ℝ) (hc : ∀ x ∈ A, f x = c) :
    let a := ∑ x ∈ A, q x
    mean q f = a * c + (1 - a) * (∑ x ∈ Aᶜ, q x * f x / (1 - a)) := by
  intro a
  have h : ∑ x ∈ Aᶜ, q x = 1 - a :=
    eq_sub_of_add_eq' ((sum_add_sum_compl A q).trans sq)
  unfold mean
  rw [← sum_add_sum_compl A]
  congr 1
  · unfold a
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [hc x hx]
  · rw [← sum_div]
    by_cases hz : 1 - a = 0
    · have z := (sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp (h.trans hz)
      rw [hz, zero_mul]
      exact sum_eq_zero fun x hx => by rw [z x hx, zero_mul]
    · exact (mul_div_cancel₀ _ hz).symm

/-- The no-fault branch for independent possibly inhomogeneous locations.
The input rates here are nonidentity probabilities, not replacement rates. -/
theorem fault_strata {I : Type*} [Fintype I] [DecidableEq I] (r : I → ℝ)
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) (f : (I → Bool) → ℝ) :
    let w := fun x : I → Bool => ∏ i, if x i then r i else 1 - r i
    let z := fun _ : I => false
    let a := ∏ i, (1 - r i)
    mean w f = a * f z + (1 - a) * (∑ x ∈ ({z} : Finset (I → Bool))ᶜ,
      w x * f x / (1 - a)) := by
  intro w z a
  have hn (x) : 0 ≤ w x := by
    refine prod_nonneg fun i _ => ?_
    split
    · exact (hr i).1
    · exact sub_nonneg.mpr (hr i).2
  have hs : ∑ x, w x = 1 := by
    refine patch_normalized (A := fun _ : I => Bool) (fun i b => if b then r i else 1 - r i) ?_
    intro i
    simp [Fintype.sum_bool]
  have hc (x) (hx : x ∈ ({z} : Finset (I → Bool))) : f x = f z := by
    rw [mem_singleton.mp hx]
  have h := stratified_mean hn hs {z} f (f z) hc
  simpa only [sum_singleton, w, z, Bool.false_eq_true, ite_false, a] using h

end
end Paper.Empirical
