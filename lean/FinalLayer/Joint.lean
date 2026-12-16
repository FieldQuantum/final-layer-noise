import FinalLayer.Pattern

/-! From the two projected one-copy bounds for each fine pattern to S24.
All rates are in natural logarithms. We use 2 ≤ exp(1) throughout. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {Ω I X : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [DecidableEq X]
variable {ν : Measure Ω} {m : Ω → Finset I → ℝ} {i j : I}
variable {F : Finset I → Finset X} {B : Finset I → Finset Point}
variable {W : Finset Point} {t : Finset X × Finset X} {L : ℕ} {loss : ℝ}

structure SliceBounds (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (F : Finset I → Finset X) (t : Finset X × Finset X) (a b : ℝ) : Prop where
  pp : EndBound ν (value m F t.1 (fun _ => 1)) a
  pn : EndBound ν (value m F t.1 (walshSign j)) a
  np : EndBound ν (value m F t.2 (walshSign i)) b
  nn : EndBound ν (value m F t.2 (fun S => walshSign i S * walshSign j S)) b

/-- There are at most L cells per defect neighborhood. Each selected
rectangle gives log-cost at most -loss on its chosen copy. -/
def Assigned (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (F : Finset I → Finset X) (t : Finset X × Finset X)
    (w L : ℕ) (loss : ℝ) : Prop :=
  ∃ s₁ s₂ : ℕ, w ≤ 25*(s₁+s₂) ∧
    SliceBounds ν m i j F t (L*(w:ℝ) - loss*s₁) (L*(w:ℝ) - loss*s₂)

theorem assigned_cost {w : ℕ} (hl : 50*(3*(L:ℝ)+49) ≤ loss)
    (h : Assigned ν m i j F t w L loss) :
    Integrable (fun u => Real.sqrt |subdet m i j F t u|) ν ∧
    (∫ u, Real.sqrt |subdet m i j F t u| ∂ν) ≤
      8 * exp ((-49-2*(L:ℝ))*w) := by
  obtain ⟨s₁,s₂,hs,hb⟩ := h
  obtain ⟨hi,hu⟩ := pattern_cost hb.pp hb.pn hb.np hb.nn
  refine ⟨hi,hu.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have h' : (w:ℝ) ≤ 25*((s₁:ℝ)+s₂) := by exact_mod_cast hs
  have h₀ : 0 ≤ loss := le_trans (by positivity) hl
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) w),
    mul_le_mul_of_nonneg_left h' h₀]

structure Patterns (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (B : Finset I → Finset Point) (W : Finset Point) (L : ℕ) (loss : ℝ)
    (F : Finset I → Finset X) (U : Finset X) (J : Finset X → Prop) : Prop where
  count : U.card ≤ L * W.card
  region : ∀ A, F A ⊆ U
  test : ∀ A C, W ⊆ B (A ∪ C) ↔ J (F A ∪ F C)
  costs : ∀ A ⊆ U, ∀ C ⊆ U, J (A ∪ C) → Assigned ν m i j F (A,C) W.card L loss

theorem patterns_cost {U : Finset X} {J : Finset X → Prop}
    (hl : 50*(3*(L:ℝ)+49) ≤ loss)
    (h : Patterns ν m i j B W L loss F U J) (hi : Integrable
      (rootCost m i j (fun S => mark W (B S))) ν) :
    (∫ u, rootCost m i j (fun S => mark W (B S)) u ∂ν) ≤ 8 * (exp (-49))^W.card := by
  classical
  let T := (U.powerset ×ˢ U.powerset).filter fun p => J (p.1 ∪ p.2)
  let f := fun (p : Finset X × Finset X) u => Real.sqrt |subdet m i j F p u|
  have he (A C : Finset I) :
      mark W (B (A ∪ C)) = if (F A,F C) ∈ T then (1:ℝ) else 0 := by
    simp [T,mark,h.test A C,h.region]
  have hp (u : Ω) : rootCost m i j (fun S => mark W (B S)) u ≤ ∑ p ∈ T, f p u := by
    rw [rootCost,grouped_det m i j F _ T he]
    exact root_sum _ _
  have ht : ∀ p ∈ T, Assigned ν m i j F p W.card L loss := by
    intro p hp'
    obtain ⟨ha,hj⟩ := mem_filter.mp hp'
    obtain ⟨ha,hc⟩ := mem_product.mp ha
    exact h.costs _ (mem_powerset.mp ha) _ (mem_powerset.mp hc) hj
  have hint : ∀ p ∈ T, Integrable (f p) ν := fun p hp' => (assigned_cost hl (ht p hp')).1
  apply (integral_mono hi (integrable_finset_sum _ hint) hp).trans
  rw [integral_finset_sum _ hint]
  apply (sum_le_sum (fun p hp' => (assigned_cost hl (ht p hp')).2)).trans
  rw [sum_const,nsmul_eq_mul]
  have hT : T.card ≤ (2^U.card)*(2^U.card) := by
    simpa only [card_product,card_powerset] using card_le_card
      (show T ⊆ U.powerset ×ˢ U.powerset from filter_subset _ _)
  have hU : (U.card:ℝ) ≤ L*(W.card:ℝ) := by exact_mod_cast h.count
  have hv : (2:ℝ)^U.card ≤ exp (L*(W.card:ℝ)) := by
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) h₂ U.card).trans
    rw [← exp_nat_mul,mul_one,exp_le_exp]
    exact hU
  have hn : (T.card:ℝ) ≤ exp (L*(W.card:ℝ)) * exp (L*(W.card:ℝ)) :=
    le_trans (by exact_mod_cast hT) (mul_self_le_mul_self (by positivity) hv)
  apply (mul_le_mul_of_nonneg_right hn (by positivity)).trans
  rw [mul_left_comm _ (8:ℝ),← exp_add,← exp_add,← exp_nat_mul]
  apply le_of_eq
  congr 2
  ring

theorem joint_of_patterns (D : Finset Point) (hl : 50*(3*(L:ℝ)+49) ≤ loss)
    (hb : ∀ A, B A ⊆ D) (hi : ∀ g, Integrable (rootCost m i j g) ν)
    (data : ∀ W ⊆ D, ∃ (F : Finset I → Finset X) (U : Finset X) (J : Finset X → Prop),
      Patterns ν m i j B W L loss F U J) :
    Joint ν m i j D B (exp (-49)) := by
  refine ⟨hb,hi,?_⟩
  intro S hs
  obtain ⟨_,_,_,h⟩ := data S hs
  exact patterns_cost hl h (hi _)

end
end FinalLayer
