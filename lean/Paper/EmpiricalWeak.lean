import Paper.EmpiricalCalibration
import Paper.EmpiricalPatchBlock

/-!
# SM S9. Fixed-mask linear XEB and deterministic weak-readout intervals

A fair restoration makes the score computable on the retained marginal,
even when the retained proposal differs from the target. For a partial
enumeration of masks the omitted contribution is bounded using the
largest noiseless output probability.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration
open Finset FinalLayer Paper.Sampler Paper.ObservableMean Paper.Empirical.Patch
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X]

theorem uniform_restore (S : Finset X) (q : (↥(univ \ S) → Bool) → ℝ) (x : X → Bool) :
    push q (fill (fun _ => 1/2) S) x =
      q (Sampler.restrict (univ \ S) x) * (1/2 : ℝ)^S.card := by
  have hb (i : X) : bit (1/2) (x i) = 1/2 := by cases h : x i <;> norm_num [bit]
  rw [push,sum_eq_single (Sampler.restrict (univ \ S) x)]
  · rw [fill_value,if_pos rfl]
    simp only [hb,prod_const]
  · exact fun z _ hz => mul_eq_zero_of_right _ ((fill_value _ _ _ _).trans (if_neg hz))
  · exact fun h => (h (mem_univ _)).elim

theorem fair_mean (p : (X → Bool) → ℝ) (S : Finset X)
    (q : (↥(univ \ S) → Bool) → ℝ) :
    mean (push q (fill (fun _ => 1/2) S)) p =
      mean q (marginalDist p (univ \ S)) * (1/2 : ℝ)^S.card := by
  have he : mean q (marginalDist p (univ \ S)) = mean (marginalDist p (univ \ S)) q :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,marginal_mean,mean,mean,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [uniform_restore]
  ring

theorem fair_score (p : (X → Bool) → ℝ) (S : Finset X)
    (q : (↥(univ \ S) → Bool) → ℝ) :
    score (Fintype.card X) p (push q (fill (fun _ => 1/2) S)) =
      score (univ \ S).card (marginalDist p (univ \ S)) q := by
  have h : (univ \ S).card + S.card = Fintype.card X := by
    rw [card_sdiff_add_card_eq_card (subset_univ S),card_univ]
  rw [score,score,fair_mean,← h,pow_add]
  have hpow : (2 : ℝ)^S.card * (1/2 : ℝ)^S.card = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (2 : ℝ)^(univ \ S).card * mean q (marginalDist p (univ \ S)) * hpow

theorem score_bounds {p q : (X → Bool) → ℝ} {u : ℝ}
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) u) (hq : ∀ x, 0 ≤ q x)
    (hs : ∑ x, q x = 1) (n : ℕ) :
    score n p q ∈ Set.Icc (-1 : ℝ) (2^n * u - 1) := by
  have hl : 0 ≤ mean q p := sum_nonneg fun i _ => mul_nonneg (hq i) (hp i).1
  have hu : mean q p ≤ u := calc
    _ ≤ ∑ i, q i*u := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i).2 (hq i)
    _ = u := by rw [← sum_mul,hs,one_mul]
  exact ⟨neg_le_sub_iff_le_add.mpr (by simpa using
    (show 0 ≤ (2 : ℝ)^n * mean q p from mul_nonneg (by positivity) hl)),
    sub_le_sub_right (mul_le_mul_of_nonneg_left hu (by positivity)) _⟩

theorem retained_score_bounds {p : (X → Bool) → ℝ} {u : ℝ}
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) u) (S : Finset X)
    {q : (↥(univ \ S) → Bool) → ℝ} (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1) :
    score (univ \ S).card (marginalDist p (univ \ S)) q ∈
      Set.Icc (-1 : ℝ) (2^Fintype.card X * u - 1) := by
  have hr := fill_stochastic (q := fun _ : X => 1/2) (fun _ => by norm_num) S
  rw [← fair_score]
  refine score_bounds hp (fun x => sum_nonneg fun i _ => mul_nonneg (hq i) (hr.1 i x)) ?_ _
  rw [sum_comm]
  refine Eq.trans ?_ hs
  exact sum_congr rfl fun i _ => by rw [← mul_sum,hr.2,mul_one]

/-- The mask set A can be chosen arbitrarily and need not include all
masks of any particular weight. -/
theorem tail_score {γ : X → ℝ} (hγ : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    {p : (X → Bool) → ℝ} {u : ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) u)
    (q : ∀ S : Finset X, (↥(univ \ S) → Bool) → ℝ)
    (hq : ∀ S x, 0 ≤ q S x) (hs : ∀ S, ∑ x, q S x = 1) (A : Finset (Finset X)) :
    let r := 1 - ∑ S ∈ A, weight γ S
    let approx := ∑ S ∈ A, weight γ S * score (univ \ S).card (marginalDist p (univ \ S)) (q S)
    score (Fintype.card X) p (push (weight γ) (fun S =>
        push (q S) (fill (fun _ => 1/2) S))) - approx ∈
      Set.Icc (-r) (r * (2^Fintype.card X * u - 1)) := by
  intro r approx
  have hr : r = ∑ S ∈ univ \ A, weight γ S := by
    rw [sum_sdiff_eq_sub (subset_univ A),weight_sum]
  have h (S : Finset X) := retained_score_bounds hp S (hq S) (hs S)
  rw [score_mix (weight_sum γ),mean,hr]
  simp_rw [fair_score]
  rw [← sum_sdiff_eq_sub (subset_univ A)]
  constructor
  · rw [← sum_neg_distrib]
    exact sum_le_sum fun S _ => by
      simpa using mul_le_mul_of_nonneg_left (h S).1 (weight_nonneg hγ S)
  · rw [sum_mul]
    exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S).2 (weight_nonneg hγ S)

end
end Paper.Empirical.Calibration
