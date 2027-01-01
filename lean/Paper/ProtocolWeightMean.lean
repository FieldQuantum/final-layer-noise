import Paper.ProtocolWeight

/-!
# SM S9. Recovering the correct one-patch mean

Normalization is removed separately for each realized list. The expected
measure on trajectories moves all mass in H to the clear representative.
Any score constant on H keeps its original expectation.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Plan

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
open Paper.RouteEstimates
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] (P : Plan X) {B : ℕ}

def collapse (x : X) := if x ∈ P.H then P.z else x

theorem cancel (t : Fin B → X) (f : Branch B → ℝ) :
    P.W t * mean (P.prob t) f = ∑ b, P.weight t b * f b := by
  rw [mean,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_assoc,prob,mul_div_cancel₀ _ (P.W_pos t).ne']

theorem filtered (t : Fin B → X) (f : X → ℝ) :
    P.W t * mean (P.prob t) (fun b => f (P.select t b)) =
      P.h * f P.z + (1 - P.α) * empirical (fun x => if x ∈ P.H then 0 else f x) t := by
  rw [P.cancel,Fintype.sum_option,empirical,← mul_div_assoc,mul_sum,sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : t j ∈ P.H <;> simp [weight,select,hj,div_mul_eq_mul_div]

theorem collapsed_mean (f : X → ℝ) :
    mean P.p (fun x => f (P.collapse x)) =
      P.h * f P.z + (1-P.α) * mean (except P.p P.z) (fun x => if x ∈ P.H then 0 else f x) := by
  have he := Conditional.split P.nonneg P.total P.z (fun x => if x ∈ P.H then 0 else f x)
  rw [if_pos P.clear,mul_zero,zero_add] at he
  unfold α
  rw [← he,mean,mean,h,sum_mul,← sum_add_sum_compl P.H]
  congr 1
  · exact sum_congr rfl fun x hx => by simp [collapse,hx]
  · rw [← sum_add_sum_compl P.H (fun x => P.p x * (if x ∈ P.H then 0 else f x)),
      sum_eq_zero (s := P.H) (fun x hx => by simp [hx]),zero_add]
    exact sum_congr rfl fun x hx => by simp [collapse,mem_compl.mp hx]

theorem weighted_mean (hB : 0 < B) (f : X → ℝ) :
    mean (P.cache B) (fun t => P.W t * mean (P.prob t) (fun b => f (P.select t b))) =
      mean P.p (fun x => f (P.collapse x)) := by
  simp_rw [P.filtered]
  rw [affine_mean (P.cache_sum B),P.collapsed_mean]
  exact congrArg (fun a => P.h * f P.z + (1-P.α) * a)
    (empirical_mean (except_sum P.total P.fault) _ hB)

theorem unbiased (hB : 0 < B) (f : X → ℝ) (hf : ∀ x ∈ P.H, f x = f P.z) :
    mean (P.cache B) (fun t => P.W t * mean (P.prob t) (fun b => f (P.select t b))) =
      mean P.p f := by
  rw [P.weighted_mean hB]
  refine congrArg (mean P.p) (funext fun x => ?_)
  by_cases h : x ∈ P.H
  · rw [collapse,if_pos h,hf x h]
  · rw [collapse,if_neg h]

theorem expected_W (hB : 0 < B) : mean (P.cache B) P.W = 1 := by
  have h := P.weighted_mean hB (fun _ => 1)
  simp only [fun t => constant_mean (P.prob_sum t),mul_one,constant_mean P.total] at h
  exact h

end
end Paper.ProtocolWeight.Plan
