import Paper.RouteEstimatesDistance

/-!
# SM S9. Marginalizing over all unused suffix faults

A likelihood statistic can depend jointly on the prefixes of every
patch. Independent marginalization preserves this nonlinear statistic.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Distance

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {X Y : R → Type}
  [∀ r, Fintype (X r)] [∀ r, Fintype (Y r)] [∀ r, DecidableEq (Y r)]

theorem image_mean (p : ∀ r, X r → ℝ) (q : ∀ r, Y r → ℝ) (g : ∀ r, X r → Y r)
    (h : ∀ r f, mean (p r) (fun x => f (g r x)) = mean (q r) f)
    (f : (∀ r, Y r) → ℝ) :
    mean (product p) (fun x => f (fun r => g r (x r))) = mean (product q) f := by
  have hm (y : ∀ r, Y r) :
      mean (product p) (fun x => if (fun r => g r (x r)) = y then 1 else 0) = product q y := by
    have he (x : ∀ r, X r) :
        (if (fun r => g r (x r)) = y then (1:ℝ) else 0) =
          ∏ r, if g r (x r) = y r then (1:ℝ) else 0 := by
      split
      · subst y
        simp
      · rename_i hne
        obtain ⟨r,hr⟩ := Function.ne_iff.mp hne
        exact (prod_eq_zero (mem_univ r) (if_neg hr)).symm
    simp_rw [he]
    refine (independent_product p (fun r x => if g r x = y r then 1 else 0)).trans ?_
    exact prod_congr rfl fun r _ =>
      (h r (fun a => if a = y r then 1 else 0)).trans (by simp [mean])
  have hf (x : ∀ r, X r) : f (fun r => g r (x r)) =
      ∑ y, (if (fun r => g r (x r)) = y then 1 else 0) * f y := by simp
  simp only [mean,hf,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by
    rw [← sum_mul]
    exact congrArg (· * f y) (hm y)

variable {I : R → Type} [∀ r, DecidableEq (I r)] [∀ r, Fintype (I r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]

abbrev Full (A : ∀ r, I r → Type) (r : R) := ∀ i, A r i
abbrev Start (A : ∀ r, I r → Type) (T : ∀ r, Finset (I r)) (r : R) :=
  ∀ i : ↥(T r), A r i

theorem prefix_joint (p : ∀ r i, A r i → ℝ) (sp : ∀ r i, ∑ a, p r i a = 1)
    (T : ∀ r, Finset (I r)) (f : (∀ r, Start A T r) → ℝ) :
    mean (product (fun r => product (p r))) (fun x => f (fun r => portion (T r) (x r))) =
      mean (product (fun r => product (portion (T r) (p r)))) f :=
  image_mean (X := Full A) (Y := Start A T) _ _ (fun r => portion (T r))
    (fun r => prefix_mean (p r) (sp r) (T r)) f

end
end Paper.RouteEstimates.Distance
