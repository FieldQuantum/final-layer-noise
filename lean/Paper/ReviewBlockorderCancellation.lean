import Paper.ChannelsConcrete

/-!
# S5: cancellation of conditional errors depends on the fill rule

Two retained bits are exactly uniform.  We perturb their joint law and
the second bit's law given loss of the first in opposite directions.
The other two masks retain their exact laws.  This is an example of the
logical limitation of an output-only bound for arbitrary conditional
approximations, independent of how an approximation was computed.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder.Cancellation
open Finset FinalLayer Paper.ChannelsConcrete
noncomputable section

def both (δ : ℝ) (y : Bool × Bool) := (1/2:ℝ) * bit (1/2-δ) y.2
def second (δ : ℝ) (b : Bool) := bit (1/2+δ) b

/-- The four masks of two independent losses at rate one half.
The first argument is the probability of filling with a zero. -/
def mixture (q δ : ℝ) (y : Bool × Bool) :=
  (both δ y + bit q y.1 * second δ y.2 + (1/2:ℝ) * bit q y.2 +
    bit q y.1 * bit q y.2)/4

theorem margins (b : Bool) :
    (∑ a, both 0 (a,b)) = second 0 b ∧ (∑ a, both 0 (b,a)) = 1/2 := by
  cases b <;> norm_num [Fintype.sum_bool,both,second,bit]

theorem conditional_probability {δ : ℝ} (h : δ ∈ Set.Icc (0:ℝ) (1/2)) :
    (∀ y, 0 ≤ both δ y) ∧ (∑ y, both δ y) = 1 ∧
    (∀ b, 0 ≤ second δ b) ∧ (∑ b, second δ b) = 1 := by
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨_,b⟩
    cases b <;> simp [both,bit] <;> linarith
  · simp [Fintype.sum_prod_type,Fintype.sum_bool,both,bit]
  · intro b
    cases b <;> simp [second,bit] <;> linarith
  · simp [Fintype.sum_bool,second,bit]

theorem mixture_probability {q δ : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : δ ∈ Set.Icc (0:ℝ) (1/2)) :
    (∀ y, 0 ≤ mixture q δ y) ∧ (∑ y, mixture q δ y) = 1 := by
  obtain ⟨h₁,_,h₂,_⟩ := conditional_probability h
  have hb (b : Bool) : 0 ≤ bit q b := by
    cases b
    · exact hq.1
    · exact sub_nonneg.mpr hq.2
  constructor
  · rintro ⟨a,b⟩
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (h₁ _)
      (mul_nonneg (hb a) (h₂ b))) (mul_nonneg (by norm_num) (hb b)))
      (mul_nonneg (hb a) (hb b))) (by norm_num)
  · simp [Fintype.sum_prod_type,Fintype.sum_bool,mixture,both,second,bit]
    ring

theorem fair (δ : ℝ) : mixture (1/2) 0 = mixture (1/2) δ := by
  funext ⟨a,b⟩
  cases a <;> cases b <;> simp [mixture,both,second,bit] <;> ring

theorem zero_fill {δ : ℝ} (h : 0 ≤ δ) :
    tv (mixture 1 0) (mixture 1 δ) = δ / 4 := by
  have he (a b : Bool) : |mixture 1 0 (a,b) - mixture 1 δ (a,b)| = δ/8 := by
    cases a <;> cases b <;> simp only [mixture,both,second,bit,Bool.false_eq_true,↓reduceIte]
    all_goals first
      | rw [abs_of_nonneg (by linarith)]; ring1
      | rw [abs_of_nonpos (by linarith)]; ring1
  simp only [tv,Fintype.sum_prod_type,Fintype.sum_bool,he]
  ring

theorem cancellation :
    (tv (both 0) (both (1/2)) + tv (second 0) (second (1/2)))/4 = 1/4 ∧
    tv (mixture (1/2) 0) (mixture (1/2) (1/2)) = 0 ∧
    tv (mixture 1 0) (mixture 1 (1/2)) = 1/8 := by
  rw [← fair (1/2),zero_fill (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num [tv,Fintype.sum_prod_type,Fintype.sum_bool,both,second,bit]
  norm_num [abs_of_pos]

end
end Paper.ReviewBlockorder.Cancellation
