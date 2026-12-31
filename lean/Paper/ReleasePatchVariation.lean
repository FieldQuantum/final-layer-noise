import Paper.ReleasePatchScores

/-!
# SM S10. From one-shot TV to the expected finite-shot XEB product

A coordinate change bound lets us account for all the shots without
losing a factor equal to their number. The independence here concerns
successive joint strings, and can be imposed after conditioning on a
shared random trajectory table. The patch coordinates may be dependent.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Empirical.Patch Paper.ObservableMean
noncomputable section

variable {X : Type} [Fintype X] {p q : X → ℝ} {M : ℕ}

/-- Pointwise differences pass through a finite average. -/
theorem mean_change (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    {f g : X → ℝ} {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) :
    |mean p f - mean p g| ≤ c := by
  rw [mean,mean,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, p x * c := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hp x)]
      exact mul_le_mul_of_nonneg_left (h x) (hp x)
    _ = c := by rw [← sum_mul,sp,one_mul]

/-- Center a bounded-range test before applying the finite TV inequality. -/
theorem mean_tv (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1)
    (f : X → ℝ) {c : ℝ} (h : ∀ x y, |f x - f y| ≤ c) :
    |mean p f - mean q f| ≤ c * tv p q := by
  have hn : (univ : Finset X).Nonempty := by
    by_contra ha
    rw [not_nonempty_iff_eq_empty.mp ha,sum_empty] at sp
    exact zero_ne_one sp
  obtain ⟨a,_,ha⟩ := exists_min_image univ f hn
  let b := f a + c / 2
  have hb (x : X) : |f x - b| ≤ c / 2 := by
    have hu := (abs_le.mp (h x a)).2
    have hl := ha x (mem_univ x)
    unfold b
    rw [abs_le]
    constructor <;> linarith
  have e : mean p f - mean q f = ∑ x, (p x - q x) * (f x - b) := by
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,sp,sq,sub_mul]
    ring
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, |p x - q x| * (c / 2) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
    _ = _ := by rw [← sum_mul,tv]; ring

private theorem iid_cons (p : X → ℝ) (f : (Fin (M+1) → X) → ℝ) :
    mean (iid p) f =
      mean p (fun x => mean (iid p) (fun xs : Fin M → X => f (Fin.cons x xs))) := by
  rw [mean,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (M+1) => X)),Fintype.sum_prod_type]
  simp only [mean,Fin.consEquiv_apply,iid,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,mul_sum,mul_assoc]
  rfl

/-- The product measures are over shots. Each individual shot can itself
be a correlated random vector. -/
theorem iid_change (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1)
    (f : (Fin M → X) → ℝ) {c : ℝ}
    (h : ∀ xs ys i, (∀ j, j ≠ i → xs j = ys j) → |f xs - f ys| ≤ c) :
    |mean (iid p) f - mean (iid q) f| ≤ M * c * tv p q := by
  induction M with
  | zero => simp [mean,iid]
  | succ M ih =>
    let tail := fun (r : X → ℝ) x =>
      mean (iid r) (fun xs : Fin M → X => f (Fin.cons x xs))
    have h₁ : |mean p (tail p) - mean q (tail p)| ≤ c * tv p q := by
      apply mean_tv sp sq
      intro x y
      apply mean_change (iid_nonneg hp) (iid_sum sp M)
      intro xs
      apply h _ _ 0
      intro j
      refine Fin.cases ?_ (fun k _ => ?_) j
      · exact fun h₀ => (h₀ rfl).elim
      · simp
    have h₂ : |mean q (tail p) - mean q (tail q)| ≤ M * c * tv p q := by
      apply mean_change hq sq
      intro x
      apply ih
      intro xs ys i he
      apply h _ _ i.succ
      intro j
      refine Fin.cases (fun _ => by simp) (fun k hk => ?_) j
      simp [he k (fun e => hk (congrArg Fin.succ e))]
    rw [iid_cons,iid_cons]
    exact (abs_sub_le _ (mean q (tail p)) _).trans
      ((add_le_add h₁ h₂).trans_eq (by push_cast; ring))

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)]

/-- Expected empirical product for independent joint shots. The scale
depends on the patch sizes but is independent of the shot count. -/
theorem expected_scores (gs : List (Instruction V)) (hm : 0 < M)
    {P Q : Outcome V → ℝ} (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (sq : ∑ x, Q x = 1) :
    |mean (iid P) (scores (M := M) gs) - mean (iid Q) (scores (M := M) gs)| ≤
      scale V * tv P Q := by
  have h := iid_change hp sp hq sq _ (scores_change gs hm)
  have hM : (M : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hM] at h
  exact h

end
end Paper.ReleasePatch
