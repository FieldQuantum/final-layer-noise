import Paper.NewLogScaleOverlap

/-!
# Averaging guessed strings over artificial masks

Truncate the number of guessed bits at four times an upper bound on its
mean. The probability of exceeding the cutoff is at most one quarter.
The retained approximation error and this tail penalty enter inside
the common overlap factor, so constant retained accuracy suffices.
-/
set_option autoImplicit false
namespace Paper.NewLogScale
open Finset Real FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
noncomputable section

def cutoff (A : ℕ) := 4*(A+1)

def gain (A : ℕ) : ℝ := exp (-(A:ℝ)) * (1/2:ℝ)^cutoff A

def delta (A : ℕ) : ℝ := gain A / 4

theorem gain_pos (A : ℕ) : 0 < gain A := by
  unfold gain
  positivity

theorem delta_pos (A : ℕ) : 0 < delta A := div_pos (gain_pos A) (by norm_num)

theorem gain_le (A : ℕ) : gain A ≤ exp (-(A:ℝ)) := by
  apply mul_le_of_le_one_right (exp_pos _).le
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem delta_le (A : ℕ) : delta A ≤ 1/4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (gain_le A).trans (exp_le_one_iff.mpr (by simp))

variable {V : Type} [Fintype V] [DecidableEq V] {p t : (V → Bool) → ℝ} {A : ℕ}

/-- A Markov penalty handles every mask larger than the cutoff. -/
theorem mask_bound (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (ht : ∑ x, t x = 1)
    (hl : ∀ x, exp (-(A:ℝ)) * p x ≤ t x)
    (S : Finset V) {q : (↥(univ \ S) → Bool) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (hqs : ∑ z, q z = 1) :
    tv t (push q (fillKernel (1/2) S)) ≤
      1 - gain A * (1 - tv (marginalDist p (univ \ S)) q - (S.card:ℝ) / cutoff A) := by
  have hn := (gain_pos A).le
  by_cases h : S.card ≤ cutoff A
  · have hw : gain A ≤ (1/2:ℝ)^S.card := by
      apply le_trans _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
      exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by simp))
    have hpt (x) : gain A * p x ≤ t x :=
      (mul_le_mul_of_nonneg_right (gain_le A) (hp x)).trans (hl x)
    have hm := guess_overlap hp hs ht S hq hqs hn hw hpt
    have hc : 0 ≤ (S.card:ℝ) / cutoff A := by positivity
    rw [mul_sub]
    linarith only [hm, mul_nonneg hn hc]
  · have hD : 0 < (cutoff A : ℝ) := by unfold cutoff; positivity
    have hm : 1 ≤ (S.card:ℝ) / cutoff A :=
      (one_le_div hD).mpr (Nat.cast_le.mpr (le_of_lt (lt_of_not_ge h)))
    have htv : 0 ≤ tv (marginalDist p (univ \ S)) q :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    have hx (x) : 0 ≤ t x := (mul_nonneg (exp_pos _).le (hp x)).trans (hl x)
    have hy (x) : 0 ≤ push q (fillKernel (1/2) S) x :=
      sum_nonneg fun z _ => mul_nonneg (hq z)
        ((fillKernel_stochastic (by norm_num) (by norm_num) S).1 z x)
    apply (SquareFar.tv_upper hx ht hy (fair_sum S hqs)).trans
    exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [htv,hm]))

private theorem mask_sum (r : ℝ) : ∑ S : Finset V, maskWeight r S = 1 := by
  rw [← powerset_univ]
  exact mask_normalized r

private theorem mask_affine (e : Finset V → ℝ) (r a D : ℝ) :
    (∑ S : Finset V, maskWeight r S * (1 - a * (1 - e S - (S.card:ℝ)/D))) =
     1 - a * (1 - (∑ S : Finset V, maskWeight r S * e S) - (Fintype.card V:ℝ)*r/D) := by
  have hr (S : Finset V) : maskWeight r S * (1 - a * (1 - e S - (S.card:ℝ)/D)) =
      maskWeight r S - a * (maskWeight r S - maskWeight r S * e S -
        maskWeight r S * S.card / D) := by ring
  simp_rw [hr]
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, mask_sum,
    ← sum_div, OracleInput.mask_mean]

theorem guess_average {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : (Fintype.card V : ℝ) * r ≤ (A:ℝ) + 1)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (ht : ∑ x, t x = 1)
    (hl : ∀ x, exp (-(A:ℝ)) * p x ≤ t x)
    (q : ∀ T : Finset V, (↥T → Bool) → ℝ)
    (hq : ∀ T z, 0 ≤ q T z) (hqs : ∀ T, ∑ z, q T z = 1) :
    tv t (push (fun S : Finset V => maskWeight r S)
      (fun S => push (q (univ \ S)) (fillKernel (1/2) S))) ≤
      1 - gain A * (3/4 - ∑ S : Finset V, maskWeight r S *
        tv (marginalDist p (univ \ S)) (q (univ \ S))) := by
  have hw (S : Finset V) : 0 ≤ maskWeight r S :=
    mul_nonneg (pow_nonneg hr _) (pow_nonneg (sub_nonneg.mpr hr') _)
  have hc : push (fun S : Finset V => maskWeight r S) (fun _ => t) = t := by
    funext x
    rw [push, ← sum_mul, mask_sum, one_mul]
  have hh := tv_mix hw (fun _ => t)
    (fun S => push (q (univ \ S)) (fillKernel (1/2) S))
  rw [hc] at hh
  apply hh.trans
  apply (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (mask_bound hp hs ht hl S (hq _) (hqs _)) (hw S)).trans
  rw [mask_affine]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (gain_pos A).le
  have hD : 0 < (cutoff A : ℝ) := by unfold cutoff; positivity
  have hu : (Fintype.card V:ℝ)*r / cutoff A ≤ 1/4 := by
    rw [div_le_iff₀ hD]
    unfold cutoff
    push_cast
    linarith only [hm]
  linarith only [hu]

end
end Paper.NewLogScale
