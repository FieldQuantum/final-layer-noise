import Paper.RouteConditionalTests
import Paper.EmpiricalWindow
import Paper.BandFlags

/-!
# Conditional dependence for the depolarized output without the mask

The true noisy law has a different posterior on erasures for each
history. Compare both of its predictors with the same ideal window
predictor. A loss in the window or on the target is charged explicitly.
-/

set_option autoImplicit false
namespace Paper.RouteConditional.Hidden
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.BandChain Paper.SquareFar
open Paper.Empirical (bitError bit_error_eq)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {γ : ℝ}
variable {p f : (V → Bool) → ℝ} {A B : Finset V}

private theorem crude (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hb : ∀ x, |f x| ≤ 1) (i : V) (B S : Finset V) :
    test (push p (kernel S)) i (condSpinOn p B i) f ≤ 2 := by
  have hu : ∑ y, push p (kernel S) y = 1 := by
    unfold push
    rw [sum_comm]
    simp only [← mul_sum,(stochastic S).2,mul_one,hs]
  calc
    _ ≤ ∑ y, push p (kernel S) y * 2 := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _
        (sum_nonneg (fun x _ => mul_nonneg (hp x) ((stochastic S).1 x y)))
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (hb y)).trans
      obtain ⟨h₀,h₁⟩ := condFalseOn_bounds hp B i y
      rw [abs_le,condSpinOn]
      cases y i <;> norm_num [signBit] <;> constructor <;> linarith
    _ = _ := by rw [← sum_mul,hu,one_mul]

/-- Charge two spin units per erased site of D. -/
private def charge (D S : Finset V) := ∑ v ∈ D, if v ∈ S then (2:ℝ) else 0

private theorem charge_sum (D : Finset V) (γ : ℝ) :
    (∑ S, maskWeight γ S * charge D S) = D.card * (2*γ) := by
  have hv (v : V) : (∑ S : Finset V, if v ∈ S then maskWeight γ S else 0) = γ := by
    simpa [BandFlags.flags,funext_iff] using
      BandFlags.maskWeight_flags γ (fun _ : Unit => v) (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ => true)
  simp only [charge,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _v ∈ D, 2 * γ := by
      refine sum_congr rfl fun v _ => ?_
      conv_rhs => rw [← hv v,mul_sum]
      refine sum_congr rfl fun S _ => ?_
      split <;> ring
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem fixed_test (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hf : Reads A f) (hb : ∀ y, |f y| ≤ 1) (B S : Finset V) (i : V) :
    let T := univ \ S
    test (push p (kernel S)) i (condSpinOn p B i) f ≤
      (if i ∈ T then deviation p (T ∩ A) i (condSpinOn p (T ∩ B) i) else 0) +
        charge (insert i B) S := by
  intro T
  have hn (v : V) : 0 ≤ (if v ∈ S then (2:ℝ) else 0) := by split <;> norm_num
  by_cases h : Disjoint (insert i B) S
  · obtain ⟨hi,hB⟩ := disjoint_insert_left.mp h
    have hT : i ∈ T := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    have hBT : B ⊆ T := fun v hv => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hB hv⟩
    rw [if_pos hT,inter_eq_right.mpr hBT,
      test_pull h p f (show Reads B (condSpinOn p B i) from fun _ _ e => condSpinOn_congr e)]
    exact le_add_of_le_of_nonneg
      (test_le hp i _ (average_reads S hf) (average_bounded S hb)) (sum_nonneg fun v _ => hn v)
  obtain ⟨v,hv,hvs⟩ := not_disjoint_iff.mp h
  refine (crude hp hs hb i B S).trans (le_add_of_nonneg_of_le ?_ ?_)
  · split
    · exact sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)
    · exact le_rfl
  · exact (if_pos hvs : (if v ∈ S then (2:ℝ) else 0) = 2).symm.le.trans
      (single_le_sum (fun u _ => hn u) hv)

/-- Expectation under the noisy distribution is taken before the
conditional probabilities in the noisy predictor are formed. -/
theorem noisy_deviation (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hB : B ⊆ A) (i : V) :
    deviation (depol γ p) A i (condSpinOn p B i) ≤
      (∑ S : Finset V, maskWeight γ S * (if i ∈ univ \ S then
        deviation p ((univ \ S) ∩ A) i (condSpinOn p ((univ \ S) ∩ B) i) else 0)) +
          (insert i B).card * (2*γ) := by
  have hq : Reads B (condSpinOn p B i) := fun _ _ h => condSpinOn_congr h
  obtain ⟨f,hf,hb,he⟩ := test_witness (depol_nonneg h₀ h₁ hp) i (hq.mono hB)
  have hm : test (depol γ p) i (condSpinOn p B i) f =
      ∑ S, maskWeight γ S * test (push p (kernel S)) i (condSpinOn p B i) f := by
    simp_rw [depol_mask_mixture,fixed_push]
    unfold test push
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    simp only [mul_assoc,mul_sum,sum_mul]
  rw [he,hm,← charge_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (fixed_test hp hs hf hb B S i)
    (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))

/-- Both conditionals on the left are computed in the *mixed noisy law*.
The right uses the mask-conditioned ideal retained histories of SM S2. -/
theorem hidden_bit {L : ℕ} {P : (Site L → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (w : ℕ) (i : Site L) :
    bitError (depol γ P) univ w i ≤
      (∑ S, maskWeight γ S * deltaSite P (univ \ S) w i) / 2 +
        (insert i (windowOf w i)).card * (2*γ) := by
  let p' := depol γ P
  let B := windowOf w i
  let q := condSpinOn P B i
  have hH := noisy_deviation hp hs h₀ h₁ (windowOf_subset_pastOf w i) i
  have hB := noisy_deviation hp hs h₀ h₁ (Subset.refl B) i
  have ht : deltaSite p' univ w i ≤
      deviation p' (pastOf i) i q + deviation p' B i q := by
    rw [deltaSite,if_pos (mem_univ i),retainedWindow,univ_inter,univ_inter,
      deviation,deviation,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add,abs_sub_comm (condSpinOn p' B i x) (q x)]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (depol_nonneg h₀ h₁ hp x)
  simp only [deviation,sub_self,abs_zero,mul_zero,sum_const_zero,ite_self,zero_add] at hB
  have hu : deviation p' B i q ≤ (insert i B).card * (2*γ) := hB
  rw [bit_error_eq]
  change deltaSite p' univ w i / 2 ≤ _
  have hv : deviation p' (pastOf i) i q ≤
      (∑ S, maskWeight γ S * deltaSite P (univ \ S) w i) + (insert i B).card * (2*γ) := hH
  change _ ≤ _ + (insert i B).card * (2*γ)
  linarith only [ht,hu,hv]

end
end Paper.RouteConditional.Hidden
