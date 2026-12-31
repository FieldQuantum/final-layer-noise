import Paper.ReviewOracleSampling
import Paper.SquareFarAffinity

/-!
# Recovering a positive overlap by guessing the missing bits

For a fixed mask, each retained string indexes a fiber of completions.
Guessing uniformly costs at most a factor of two per missing bit in
overlap. The target may itself have noise, provided a fixed fraction of
the original law survives pointwise. No division by zero arises, even for
retained strings of probability zero.
-/
set_option autoImplicit false
namespace Paper.NewLogScale
open Finset Real FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
noncomputable section

private theorem fiber_min {X : Type} (s : Finset X) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {b : ℝ} (hb : 0 ≤ b) :
    min (∑ x ∈ s, p x) b ≤ ∑ x ∈ s, min (p x) b := by
  by_cases hh : ∀ x ∈ s, p x ≤ b
  · have he : (∑ x ∈ s, min (p x) b) = ∑ x ∈ s, p x :=
      sum_congr rfl (fun x hx => min_eq_left (hh x hx))
    rw [he]
    exact min_le_left _ _
  push_neg at hh
  obtain ⟨i, hi, hbi⟩ := hh
  have h := single_le_sum (f := fun x => min (p x) b) (fun x _ => le_min (hp x) hb) hi
  dsimp only at h
  rw [min_eq_right hbi.le] at h
  exact (min_le_right _ _).trans h

variable {V : Type} [Fintype V] [DecidableEq V] {p t : (V → Bool) → ℝ}

theorem fair_sum (S : Finset V) {q : (↥(univ \ S) → Bool) → ℝ}
    (hs : ∑ z, q z = 1) :
    ∑ x, push q (fillKernel (1/2) S) x = 1 := by
  unfold push
  rw [sum_comm]
  simp_rw [← mul_sum, (fillKernel_stochastic (q := 1/2) (by norm_num) (by norm_num) S).2,
    mul_one]
  exact hs

private theorem fiber_overlap (hp : ∀ x, 0 ≤ p x)
    (T : Finset V) {q : (↥T → Bool) → ℝ} (hq : ∀ z, 0 ≤ q z) :
    (∑ z, min (marginalDist p T z) (q z)) ≤
      ∑ x, min (p x) (q (Paper.Sampler.restrict T x)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict T)
    (fun _ _ => mem_univ _) (f := fun x => min (p x) (q (Paper.Sampler.restrict T x)))]
  apply sum_le_sum
  intro z _
  have hm : marginalDist p T z =
      ∑ x ∈ univ.filter (fun x => Paper.Sampler.restrict T x = z), p x := by
    unfold marginalDist marginalOn
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, agreeOn_pad_iff Subset.rfl,
      funext_iff, Paper.Sampler.restrict]
  rw [hm]
  apply (fiber_min _ hp (hq z)).trans
  exact sum_le_sum fun x hx => by rw [(mem_filter.mp hx).2]

/-- A common overlap factor may be any nonnegative number bounded by
the surviving fraction and by the probability of a particular completion. -/
theorem guess_overlap (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (ht : ∑ x, t x = 1)
    (S : Finset V) {q : (↥(univ \ S) → Bool) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (hqs : ∑ z, q z = 1)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : a ≤ (1/2:ℝ)^S.card)
    (hl : ∀ x, a * p x ≤ t x) :
    a * (1 - tv (marginalDist p (univ \ S)) q) ≤
      1 - tv t (push q (fillKernel (1/2) S)) := by
  rw [SquareFar.tv_overlap (SquareFar.marginal_sum hs _) hqs,
    SquareFar.tv_overlap ht (fair_sum S hqs)]
  apply (mul_le_mul_of_nonneg_left (fiber_overlap hp (univ \ S) hq) ha).trans
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [ReviewOracle.fair_fill]
  refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) ha).trans (hl x)) ?_
  rw [mul_comm (q _)]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ha).trans
    (mul_le_mul_of_nonneg_right hsmall (hq _))

end
end Paper.NewLogScale
