import Paper.ProtocolWeightProduct

/-!
# SM S9. The product weight works for joint likelihood scores

Expand a general test into indicators of complete fault assignments.
A complete assignment is a product event over patches. This proves
the corrected expectation even when the positive part in the TV
estimator couples every patch.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Multi

open Finset Paper.ObservableMean
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {X : R → Type}
  [∀ r, Fintype (X r)] [∀ r, DecidableEq (X r)]
  (P : ∀ r, Plan (X r)) {B : ℕ}

private def atom (x y : ∀ r, X r) : ℝ :=
  ∏ r, if y r = x r then 1 else 0

omit [DecidableEq R] [∀ r, Fintype (X r)] in
private theorem atom_eq (x y : ∀ r, X r) :
    atom x y = if y = x then 1 else 0 := by
  split
  · subst y
    simp [atom]
  · rename_i h
    obtain ⟨r,hr⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ r) (if_neg hr)

private theorem by_atoms {Y : Type} [Fintype Y] (p : Y → ℝ)
    (g : Y → ∀ r, X r) (f : (∀ r, X r) → ℝ) :
    mean p (fun y => f (g y)) =
      ∑ x, mean p (fun y => atom x (g y)) * f x := by
  simp only [mean,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp [atom_eq]

theorem weighted_mean (hB : 0 < B) (f : (∀ r, X r) → ℝ) :
    mean (caches P B) (fun t => scale P t *
        mean (choose P t) (fun b => f (selected P t b))) =
      mean (original P) (fun x => f (collapsed P x)) := by
  rw [by_atoms (original P) (collapsed P)]
  simp_rw [fun t => by_atoms (choose P t) (selected P t) f]
  rw [mean]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  simp_rw [mul_assoc]
  exact congrArg (· * f x) (product_test P hB
    (fun r y => if y = x r then 1 else 0))

theorem unbiased (hB : 0 < B) (f : (∀ r, X r) → ℝ)
    (hf : ∀ x, f (collapsed P x) = f x) :
    mean (caches P B) (fun t => scale P t *
        mean (choose P t) (fun b => f (selected P t b))) = mean (original P) f := by
  simp_rw [weighted_mean P hB,hf]

end
end Paper.ProtocolWeight.Multi
