import Paper.EmpiricalPatchEstimate
import Paper.EmpiricalScores

/-!
# SM S10. Product of empirical linear XEB scores

Each shot is a full string across all patches. No independence of patch
coordinates is used for the effect of changing one shot. The bound is
uniform over ideal circuits and hence can be loose for large registers.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Patch
open Paper.ObservableMean
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {M : ℕ}

/-- SM 2904–2925. First form the average on each patch of an instance,
then take the product. The ideal evaluator uses the noiseless circuit. -/
def scores (gs : List (Instruction V)) (xs : Fin M → Outcome V) : ℝ :=
  ∏ r, xeb (Fintype.card (V r)) (bornProb (patchState gs r)) (fun i => xs i r)

/-- Number of patches times the dimension of the full register. -/
def scale (V : R → Type) [∀ r, Fintype (V r)] : ℝ :=
  (Fintype.card R : ℝ) * ∏ r, (2 : ℝ) ^ Fintype.card (V r)

private theorem xeb_bound {X : Type} {p : X → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (xs : Fin M → X) (hm : 0 < M) :
    |xeb n p xs| ≤ 2 ^ n := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  have he : empirical p xs ≤ 1 := by
    rw [empirical, div_le_iff₀ hm']
    simpa using sum_le_sum (s := univ) (fun i _ => (hp (xs i)).2)
  have h₀ : 0 ≤ empirical p xs :=
    div_nonneg (sum_nonneg fun i _ => (hp (xs i)).1) hm'.le
  have hd : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [xeb_affine,abs_le]
  constructor
  · linarith only [hd, mul_nonneg (zero_le_one.trans hd) h₀]
  · linarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans hd)]

private theorem xeb_change {X : Type} {p : X → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) {xs ys : Fin M → X} (i : Fin M) (h : ∀ j, j ≠ i → xs j = ys j) :
    |xeb n p xs - xeb n p ys| ≤ 2 ^ n / (M : ℝ) := by
  rw [xeb,xeb,sub_sub_sub_cancel_right,← mul_sub,← sum_sub_distrib,sum_eq_single i]
  · have h₁ : |p (xs i) - p (ys i)| ≤ 1 := by
      rw [abs_le]
      have ⟨a,b⟩ := hp (xs i)
      have ⟨c,d⟩ := hp (ys i)
      constructor <;> linarith
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n / M)]
    exact mul_le_of_le_one_right (by positivity) h₁
  · exact fun j _ hj => by rw [h j hj,sub_self]
  · exact fun hi => (hi (mem_univ i)).elim

omit [Fintype R] in
private theorem prod_change (s : Finset R) (f g d : R → ℝ) (m : ℝ)
    (hf : ∀ r, |f r| ≤ d r) (hg : ∀ r, |g r| ≤ d r)
    (h : ∀ r, |f r - g r| ≤ d r / m) :
    |∏ r ∈ s, f r - ∏ r ∈ s, g r| ≤ s.card * (∏ r ∈ s, d r) / m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [card_insert_of_not_mem hr, prod_insert hr, prod_insert hr, prod_insert hr]
    have hb : |∏ j ∈ s, g j| ≤ ∏ j ∈ s, d j := by
      rw [Finset.abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hg j
    apply (abs_sub_le _ (f r * ∏ j ∈ s, g j) _).trans
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hf r) ih (abs_nonneg _) ((abs_nonneg _).trans (hf r)))
      (mul_le_mul (h r) hb (abs_nonneg _) ((abs_nonneg _).trans (h r)))).trans_eq ?_
    push_cast
    ring

/-- Changing a single joint shot can affect every patch, irrespective
of the dependence among the patch coordinates. -/
theorem scores_change (gs : List (Instruction V)) (hm : 0 < M)
    (xs ys : Fin M → Outcome V) (i : Fin M) (h : ∀ j, j ≠ i → xs j = ys j) :
    |scores gs xs - scores gs ys| ≤ scale V / M := by
  have hp (r : R) (x : V r → Bool) : bornProb (patchState gs r) x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bornProb_nonneg _ _, (single_le_sum (f := bornProb (patchState gs r))
      (fun _ _ => bornProb_nonneg _ _) (mem_univ x)).trans_eq (patch_sum gs r)⟩
  apply prod_change univ _ _ (fun r => 2 ^ Fintype.card (V r)) M
  · exact fun r => xeb_bound (hp r) _ _ hm
  · exact fun r => xeb_bound (hp r) _ _ hm
  · exact fun r => xeb_change (hp r) _ i (fun j hj => congrFun (h j hj) r)

end
end Paper.ReleasePatch
