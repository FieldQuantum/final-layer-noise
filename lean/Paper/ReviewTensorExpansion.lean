import Paper.CycleColumnsDenominator

/-!
# Finite sums of bounded-length products

Expansion witnesses contain only the specified scalar entries. Constants
zero and one use the empty sum and the empty product respectively.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

def Expansion (E : ℂ → Prop) (k : ℕ) (z : ℂ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (p : X → List ℂ),
    (∀ a, (p a).length ≤ k ∧ ∀ c ∈ p a, E c) ∧ z = ∑ a, (p a).prod

namespace Expansion
variable {E : ℂ → Prop} {k l : ℕ} {x y : ℂ}

theorem zero : Expansion E k 0 :=
  ⟨Empty, inferInstance, fun _ => [], by simp⟩

theorem one : Expansion E k 1 :=
  ⟨Unit, inferInstance, fun _ => [], by simp⟩

theorem scalar (hx : E x) : Expansion E 1 x :=
  ⟨Unit, inferInstance, fun _ => [x], by simp [hx]⟩

theorem widen (h : Expansion E k x) (hk : k ≤ l) : Expansion E l x := by
  obtain ⟨X, iX, p, hp, he⟩ := h
  exact ⟨X, iX, p, fun a => ⟨(hp a).1.trans hk, (hp a).2⟩, he⟩

theorem add (hx : Expansion E k x) (hy : Expansion E k y) : Expansion E k (x+y) := by
  obtain ⟨X, iX, p, hp, he⟩ := hx
  obtain ⟨Y, iY, q, hq, hf⟩ := hy
  refine ⟨X ⊕ Y, inferInstance, Sum.elim p q, ?_, ?_⟩
  · rintro (a|b)
    · exact hp a
    · exact hq b
  · rw [Fintype.sum_sum_type, he, hf]; rfl

theorem mul (hx : Expansion E k x) (hy : Expansion E l y) :
    Expansion E (k+l) (x*y) := by
  obtain ⟨X, iX, p, hp, he⟩ := hx
  obtain ⟨Y, iY, q, hq, hf⟩ := hy
  refine ⟨X × Y, inferInstance, fun a => p a.1 ++ q a.2, ?_, ?_⟩
  · rintro ⟨a,b⟩
    simp only [List.length_append, List.mem_append]
    exact ⟨Nat.add_le_add (hp a).1 (hq b).1,
      fun c hc => hc.elim ((hp a).2 c) ((hq b).2 c)⟩
  · rw [Fintype.sum_prod_type, he, hf, sum_mul]
    simp only [List.prod_append, mul_sum]

theorem sum {X : Type} (I : Finset X) (p : X → ℂ) (h : ∀ a ∈ I, Expansion E k (p a)) :
    Expansion E k (∑ a ∈ I, p a) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert a I ha ih =>
    rw [sum_insert ha]
    exact add (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))

theorem prod {X : Type} (I : Finset X) (p : X → ℂ) (d : X → ℕ)
    (h : ∀ a ∈ I, Expansion E (d a) (p a)) :
    Expansion E (∑ a ∈ I, d a) (∏ a ∈ I, p a) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert a I ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact mul (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))

theorem list {X : Type} (I : List X) (p : X → ℂ) (h : ∀ a ∈ I, Expansion E k (p a)) :
    Expansion E (k*I.length) (I.map p).prod := by
  induction I with
  | nil => rw [List.map_nil, List.prod_nil]; exact one
  | cons a I ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.map_cons, List.prod_cons]
    exact mul (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end Expansion

end
end Paper.ReviewTensor
