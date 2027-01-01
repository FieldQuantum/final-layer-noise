import Paper.LabelWordsMask

/-!
# TV stability of the finite five-label sampler

For fixed retained code, input table, and word length, the entire computation
after choosing labels is a common stochastic map. The loss in TV is at most
the sum of the sitewise TV errors in the five probabilities.
-/

set_option autoImplicit false

namespace Paper.LabelWords
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Heterogeneous
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X]

private theorem tv_overlap (p q : X → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    tv p q = 1 - ∑ x, min (p x) (q x) := by
  have he (x : X) : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    rcases le_total (p x) (q x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  unfold tv
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp, hq]
  ring

omit [Fintype V] in
private theorem deficit (r : V → ℝ) (h : ∀ i, 0 ≤ r i) (h' : ∀ i, r i ≤ 1)
    (s : Finset V) : 1 - ∏ i ∈ s, r i ≤ ∑ i ∈ s, (1 - r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, show 1 - r i * ∏ j ∈ s, r j =
      1 - r i + r i * (1 - ∏ j ∈ s, r j) by ring]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ih (h i)).trans
      (mul_le_of_le_one_left (sum_nonneg fun j _ => sub_nonneg.mpr (h' j)) (h' i)))

variable [DecidableEq V]

theorem joint_sum (p : V → Label → ℝ) (hp : ∀ i, ∑ t, p i t = 1) :
    ∑ labels, joint p labels = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => hp i

/-- The product of the pointwise common masses fits inside the common
mass of the product laws. This works for heterogeneous site weights. -/
theorem joint_tv (p q : V → Label → ℝ) (hp : ∀ i t, 0 ≤ p i t)
    (hq : ∀ i t, 0 ≤ q i t) (hp' : ∀ i, ∑ t, p i t = 1) (hq' : ∀ i, ∑ t, q i t = 1) :
    tv (joint p) (joint q) ≤ ∑ i, tv (p i) (q i) := by
  let r := fun i t => min (p i t) (q i t)
  have hr (i t) : 0 ≤ r i t := le_min (hp i t) (hq i t)
  have hs (i) : ∑ t, r i t ≤ 1 :=
    (sum_le_sum fun t _ => min_le_left (p i t) (q i t)).trans_eq (hp' i)
  rw [tv_overlap _ _ (joint_sum p hp') (joint_sum q hq')]
  calc
    _ ≤ 1 - ∑ labels, joint r labels := by
      apply sub_le_sub_left
      apply sum_le_sum
      intro labels _
      exact le_min (prod_le_prod (fun i _ => hr i (labels i)) (fun _ _ => min_le_left _ _))
        (prod_le_prod (fun i _ => hr i (labels i)) (fun _ _ => min_le_right _ _))
    _ = 1 - ∏ i, ∑ t, r i t := by rw [Fintype.prod_sum]; rfl
    _ ≤ ∑ i, (1 - ∑ t, r i t) :=
      deficit _ (fun i => sum_nonneg fun t _ => hr i t) hs _
    _ = _ := sum_congr rfl fun i _ => (tv_overlap _ _ (hp' i) (hq' i)).symm

variable {L b : ℕ}

/-- The local perturbation estimate applies to any retained word algorithm.
Only the first (label) array is perturbed, with the same second array in both
laws. In particular changing the common mask does not incur a second charge. -/
theorem tv_le (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b)
    (run : Run L b) {g : ℝ} {γ q : Site L → ℝ} (hg : 0 ≤ g) (hle : ∀ i, g ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    tv (maskedLaw g γ q (retainedLaw run)) (law counts run) ≤
      ∑ i, tv (Heterogeneous.labelWeight g (γ i) (q i)) (weight b counts i) := by
  rw [← exact_mask hle hγ, law_eq counts htot]
  have hs := fun i => label_spec hg (hle i) (hγ i) (hq i)
  exact (tv_push _ _ (kernel_stochastic run)).trans
    (joint_tv _ _ (fun i => (hs i).1) (weight_nonneg b counts)
      (fun i => (hs i).2.1) (weight_sum counts htot))

/-- Complete additive estimate for independent heterogeneous replacement.
The first term charges only the exact common-mask retained marginal errors. -/
theorem product_tv_le (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b)
    (run : Run L b) {g : ℝ} {γ q : Site L → ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i, g ≤ γ i) (hγ : ∀ i, γ i ≤ 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (p : (Site L → Bool) → ℝ) :
    tv (push p (productKernel γ q)) (law counts run) ≤
      (∑ S : Finset (Site L), maskWeight g S *
        tv (marginalDist p (univ \ S)) (retainedLaw run (univ \ S))) +
      ∑ i, tv (Heterogeneous.labelWeight g (γ i) (q i)) (weight b counts i) :=
  (tv_triangle _ (maskedLaw g γ q (retainedLaw run)) _).trans
    (add_le_add (common_mask_tv hg hle hγ hq p (retainedLaw run))
      (tv_le counts htot run hg.1 hle hγ hq))

end
end Paper.LabelWords
