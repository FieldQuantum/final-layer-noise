import Paper.EmpiricalWeakCollisionRows

/-!
# SM S9. Linear XEB controlled by ideal self-score

The estimate uses only the ideal collision probability and a count of
retained qubits in the last row. Removing sites cannot increase this
count, so the unmasked patch also controls every omitted mask.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration.Collision

open Finset Paper.Sampler Paper.ObservableMean Paper.Empirical.Patch
open Paper.Circuit (Site)
noncomputable section

theorem mean_bound {I : Type} [Fintype I] (p q : I → ℝ) (c : ℕ)
    (h : (∑ i, q i ^ 2) ≤ (2:ℝ)^c * ∑ i, p i ^ 2) :
    mean q p ≤ (1+(2:ℝ)^c)/2 * ∑ i, p i ^ 2 := by
  have ht : 2 * mean q p ≤ (∑ i, p i ^ 2) + (∑ i, q i ^ 2) := by
    rw [mean,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (p i - q i)]
  linarith

variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}

def upper (P : (X → Bool) → ℝ) (c : ℕ) : ℝ :=
  (1+2^c)/2 * (1 + score (Fintype.card X) P P) - 1

theorem self_collision (P : (X → Bool) → ℝ) :
    1 + score (Fintype.card X) P P = (2:ℝ)^Fintype.card X * ∑ x, P x ^ 2 := by
  simp only [score,mean,sq]
  ring

theorem upper_zero (P : (X → Bool) → ℝ) :
    upper P 0 = score (Fintype.card X) P P := by
  unfold upper
  ring

theorem upper_mono (P : (X → Bool) → ℝ) {c d : ℕ} (h : c ≤ d) :
    upper P c ≤ upper P d := by
  rw [upper,upper,self_collision]
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

variable {P : (X → Bool) → ℝ}

theorem proposal_interval (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    score T.card (marginalDist P T) (proposal P e T w) ∈
      Set.Icc (-1 : ℝ) (upper P (lastCount e T r w)) := by
  have hmean : 0 ≤ mean (proposal P e T w) (marginalDist P T) :=
    sum_nonneg fun z _ => mul_nonneg (proposal_nonneg hp e T w z)
      (marginalOn_nonneg hp T (pad T z))
  rw [score,upper,self_collision]
  constructor
  · have hn := mul_nonneg (by positivity : (0:ℝ) ≤ 2^T.card) hmean
    linarith
  · apply sub_le_sub_right
    calc
      _ ≤ (2:ℝ)^T.card * ((1+2^lastCount e T r w)/2 * ∑ z, marginalDist P T z ^ 2) :=
        mul_le_mul_of_nonneg_left (mean_bound _ _ _
          (proposal_sq hp hs e T r w hRows)) (by positivity)
      _ = (1+2^lastCount e T r w)/2 * ((2:ℝ)^T.card * ∑ z, marginalDist P T z ^ 2) :=
        mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (retained P T) (by positivity)

theorem mask_interval (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (r w : ℕ)
    (hRows : ∀ i, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) (S : Finset X) :
    proposalScore P e w S ∈ Set.Icc (-1 : ℝ) (upper P (lastCount e univ r w)) := by
  have h := proposal_interval hp hs e (univ \ S) r w (fun i _ => hRows i)
  exact ⟨h.1,h.2.trans (upper_mono P (last_mono e (subset_univ _) r w))⟩

theorem mask_full (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (w : ℕ) (hf : full e univ w) (S : Finset X) :
    proposalScore P e w S ∈ Set.Icc (-1 : ℝ) (score (Fintype.card X) P P) := by
  have h := no_omission hp hs e (univ \ S) w
    (fun i _ j _ => hf i (mem_univ _) j (mem_univ _))
  rw [proposalScore,h,score,score]
  simp only [mean,← sq]
  exact ⟨by have hn : 0 ≤ (2:ℝ)^(univ \ S).card *
                    ∑ z, marginalDist P (univ \ S) z ^ 2 := by positivity
            linarith,
    sub_le_sub_right (retained P (univ \ S)) _⟩

end
end Paper.Empirical.Calibration.Collision
