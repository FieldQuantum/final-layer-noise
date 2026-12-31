import Paper.NewFixedProgram
import Paper.ObservableMean

/-!
# Arbitrary downstream tests for the supplied-mask sampler

For every fixed circuit and supplied mask, a single TV error bound controls
all acceptance tests on the sampled string simultaneously. This statement
compares output laws. It does not assert that one observed string suffices
to estimate every expectation from data.
-/

set_option autoImplicit false
namespace Paper.NewApplications
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.ObservableMean (mean)
noncomputable section

theorem acceptance_iff {X : Type} [Fintype X] {p q : X → ℝ}
    (hm : ∑ x, p x = ∑ x, q x) (ε : ℝ) :
    tv p q ≤ ε ↔ ∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      |mean q f - mean p f| ≤ ε := by
  have he (f : X → ℝ) :
      ∑ x, (q x - p x) * (2*f x-1) = 2 * (mean q f - mean p f) := by
    have h (x : X) : (q x - p x) * (2*f x - 1) =
        2 * (q x * f x - p x * f x) - (q x - p x) := by ring
    simp only [h, sum_sub_distrib, ← mul_sum, hm, sub_self, sub_zero, mean]
  constructor
  · intro ht f hf
    have h : |2*(mean q f - mean p f)| ≤ 2*tv p q := by
      rw [← he, tv, mul_div_cancel₀ _ (by norm_num)]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_sub_comm (q x)]
      obtain ⟨h₀,h₁⟩ := hf x
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith
  · intro ht
    let f := fun x => if p x ≤ q x then (1:ℝ) else 0
    have h (x : X) : (q x - p x) * (2*f x-1) = |p x - q x| := by
      by_cases h : p x ≤ q x
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        simp only [f, if_pos h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        simp only [f, if_neg h]
        ring
    have h₁ := he f
    simp_rw [h] at h₁
    have h₂ := le_trans (le_abs_self _) (ht f (by intro x; simp [f]; split <;> simp))
    unfold tv
    linarith

/-- The good-circuit event in Corollary 1 can equivalently be stated
using every downstream randomized acceptance test, without a union bound. -/
theorem supplied_tests {σ : ℕ → Fin 4} {L d : ℕ}
    (o : Service σ L d) (K M J : ℕ) (S : Finset (Site L)) (U : Ensemble σ L d) (ε : ℝ) :
    NewFixed.error o K M J S U ≤ ε ↔
      ∀ f : (↥(univ \ S) → Bool) → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
        |mean (LabelWords.empirical fun s : NewFixed.Seed M J S =>
            (NewFixed.run o K M J S s).1) f -
          mean (Sampler.marginalDist (born σ L d (SpecialUnitary.embed U)) (univ \ S)) f| ≤ ε := by
  unfold NewFixed.error
  apply acceptance_iff
  rw [MainTheorems.sampler_marginalDist_sum_one (born_sum σ L d (SpecialUnitary.embed U)),
      LabelWords.empirical_sum]

end
end Paper.NewApplications
