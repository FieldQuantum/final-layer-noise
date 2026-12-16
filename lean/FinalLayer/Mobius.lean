import FinalLayer.Pair

/-! Inclusion-exclusion on the finite set of defective blocks. The
support test below needs only one bit whose toggle leaves the event fixed. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {X : Type*} [DecidableEq X]

def mob (J : Finset X → ℝ) (W : Finset X) : ℝ :=
  ∑ A ∈ W.powerset, (-1:ℝ)^(W.card - A.card) * J A

def family (D : Finset X) (J : Finset X → ℝ) :=
  D.powerset.filter fun W => mob J W ≠ 0

def mark (W T : Finset X) : ℝ := if W ⊆ T then 1 else 0

theorem mob_insert (J : Finset X → ℝ) {x : X} {W : Finset X} (hx : x ∉ W) :
    mob J (insert x W) = mob (fun A => J (insert x A)) W - mob J W := by
  unfold mob
  rw [sum_powerset_insert hx,add_comm,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro A ha
  have h := mem_powerset.mp ha
  have hn : x ∉ A := fun e => hx (h e)
  have hc := card_le_card h
  rw [card_insert_of_not_mem hx,card_insert_of_not_mem hn,Nat.succ_sub_succ_eq_sub,
    show W.card+1-A.card = W.card-A.card+1 by omega,pow_succ]
  ring

theorem mob_recover (T : Finset X) (J : Finset X → ℝ) :
    ∑ W ∈ T.powerset, mob J W = J T := by
  induction T using Finset.induction_on generalizing J with
  | empty => simp [mob]
  | @insert x S hx ih =>
    rw [sum_powerset_insert hx,← sum_add_distrib]
    apply Eq.trans _ (ih (fun A => J (insert x A)))
    apply sum_congr rfl
    intro W hw
    rw [mob_insert J (show x ∉ W from fun h => hx (mem_powerset.mp hw h))]
    ring

theorem boolean_expansion {D T : Finset X} (hT : T ⊆ D) (J : Finset X → ℝ) :
    J T = ∑ W ∈ family D J, mob J W * mark W T := by
  have he : ∑ W ∈ family D J, mob J W * mark W T =
      ∑ W ∈ D.powerset, mob J W * mark W T := by
    apply sum_subset (filter_subset _ _)
    intro A ha hn
    have hz : mob J A = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨ha,h⟩)
    rw [hz,zero_mul]
  have hh : (D.powerset.filter fun W => W ⊆ T) = T.powerset := by
    ext W
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h => h.trans hT
  rw [he,← mob_recover T J,← hh,sum_filter]
  simp [mark,mul_ite]

theorem mob_change {D W : Finset X} {J : Finset X → ℝ} (hw : W ∈ family D J)
    {x : X} (hx : x ∈ W) :
    ∃ A ⊆ W.erase x, J (insert x A) ≠ J A := by
  by_contra! he
  apply (mem_filter.mp hw).2
  rw [← insert_erase hx, mob_insert _ (not_mem_erase _ _), sub_eq_zero]
  unfold mob
  apply sum_congr rfl
  intro A ha
  dsimp only
  rw [he A (mem_powerset.mp ha)]

omit [DecidableEq X] in
theorem mob_bound (J : Finset X → ℝ) (hj : ∀ A, |J A| ≤ 1) (W : Finset X) :
    |mob J W| ≤ 2^W.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h : ∀ A ∈ W.powerset, |(-1:ℝ)^(W.card-A.card)*J A| ≤ 1 := by
    intro A _
    simpa [abs_mul, abs_pow] using hj A
  refine (sum_le_sum h).trans ?_
  simp

theorem mark_union (A B T : Finset X) :
    mark A T * mark B T = mark (A ∪ B) T := by
  simp only [mark, union_subset_iff]
  by_cases ha : A ⊆ T <;> by_cases hb : B ⊆ T <;> simp [ha,hb]

def partitionZ (D : Finset X) (J : Finset X → ℝ) (z : ℝ) :=
  ∑ W ∈ family D J, z^W.card

end
end FinalLayer
