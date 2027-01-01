import Paper.AllToAllMoments
import Paper.AllToAllDepth

/-! Marginal collision tests in the swap basis. Summing the Walsh squares over
the retained cube leaves exactly one factor 1/2 for each discarded swap. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset FinalLayer Paper.CircuitDisintegration
noncomputable section

section Marginal
variable {V : Type} [DecidableEq V] [Fintype V]

theorem swap_test (T H : Finset V) (A : Finset ↥T) :
    swapCoeff H (wordZ (A.image Subtype.val)) = (1/2 : ℝ)^H.card *
      ∏ i ∈ A, if i.val ∈ H then (1 : ℝ) else 0 := by
  have hz (x : V) : wordZ (A.image Subtype.val) x ≠ 0 ↔ x ∈ A.image Subtype.val := by
    by_cases h : x ∈ A.image Subtype.val <;> simp [wordZ,h,show (3:PLabel) ≠ 0 by decide]
  simp only [swapCoeff,hz]
  by_cases h : ∀ x ∈ A.image Subtype.val, x ∈ H
  · have h₁ : (∏ i ∈ A, if i.val ∈ H then (1 : ℝ) else 0) = 1 :=
      prod_eq_one fun i hi => if_pos (h _ (mem_image_of_mem _ hi))
    rw [if_pos h,h₁,mul_one]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [prod_eq_zero hi (if_neg hx'), mul_zero]

theorem sum_swap_test (S H : Finset V) :
    (∑ A : Finset ↥(univ \ S), swapCoeff H (wordZ (A.image Subtype.val))) =
      (1/2 : ℝ)^(H ∩ S).card := by
  let T := univ \ S
  let f (i : V) := if i ∈ H then (1:ℝ) else 0
  have hsum : (∑ A : Finset ↥T, ∏ i ∈ A, f i.val) = 2 ^ (H \ S).card := by
    have h := prod_one_add (f := fun i : ↥T => f i.val) univ
    rw [powerset_univ] at h
    have h₁ (i : V) : 1 + f i = if i ∈ H then (2:ℝ) else 1 := by
      by_cases hi : i ∈ H <;> norm_num [f,hi]
    have hT : T ∩ H = H \ S := by ext x; simp [T,and_comm]
    rw [← h,prod_coe_sort T (fun i => 1 + f i)]
    simp only [h₁, prod_ite, prod_const,one_pow,mul_one,filter_mem_eq_inter,hT]
  simp_rw [swap_test]
  rw [← mul_sum]
  change (1/2 : ℝ)^H.card * (∑ A : Finset ↥T, ∏ i ∈ A, f i.val) = _
  rw [hsum,← card_sdiff_add_card_inter H S,pow_add,mul_right_comm,
    ← mul_pow,show (1/2 : ℝ)*2=1 by norm_num,one_pow,one_mul]


theorem expansion_marginal (a : Finset V → ℝ) (S : Finset V) :
    (∑ A : Finset ↥(univ \ S), expand a (wordZ (A.image Subtype.val))) =
      ∑ H, a H * (1/2 : ℝ)^(H ∩ S).card := by
  unfold expand
  rw [sum_comm]
  exact sum_congr rfl fun H _ => by rw [← mul_sum,sum_swap_test]

theorem half_le_one (k : ℕ) : (1/2 : ℝ)^k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem paired_test (S H : Finset V) :
    (1/2 : ℝ)^(H ∩ S).card + (1/2 : ℝ)^(Hᶜ ∩ S).card ≤ 1 + (1/2 : ℝ)^S.card := by
  have hab : (H ∩ S).card + (Hᶜ ∩ S).card = S.card := by
    rw [inter_comm H S,show Hᶜ ∩ S = S \ H by ext; simp [and_comm],card_inter_add_card_sdiff]
  have hp := mul_nonneg (sub_nonneg.mpr (half_le_one (H ∩ S).card))
    (sub_nonneg.mpr (half_le_one (Hᶜ ∩ S).card))
  rw [← hab,pow_add]
  linarith

end Marginal

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {ε : ℝ}

theorem weight_pairing (d : ℕ) (S : Finset V) :
    (∑ H, weights d H * (1/2 : ℝ)^(H ∩ S).card) ≤
      (1+(1/2 : ℝ)^S.card)/2 * Z V d := by
  have hc : (∑ H, weights d H * (1/2 : ℝ)^(Hᶜ ∩ S).card) =
      ∑ H, weights d H * (1/2 : ℝ)^(H ∩ S).card := by
    rw [← sum_compl (fun H => weights d H * (1/2 : ℝ)^(H ∩ S).card)]
    simp_rw [weights_compl]
  have h := sum_le_sum (s := univ) fun H _ =>
    mul_le_mul_of_nonneg_left (paired_test S H) (weights_nonneg d H)
  simp only [mul_add,sum_add_distrib,hc,mul_one,← sum_mul] at h
  unfold Z total
  linarith

theorem marginal_collision_bound (h : Z V d ≤ 2 + ε^2) (S : Finset V) :
    (∑ A : Finset ↥(univ \ S), expand (weights d) (wordZ (A.image Subtype.val))) - 1 ≤
      (1/2 : ℝ)^S.card + ε^2 := by
  rw [expansion_marginal]
  have hm := (weight_pairing d S).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  linarith [mul_le_of_le_one_left (sq_nonneg ε) (half_le_one S.card)]

end
end Paper.AllToAll
