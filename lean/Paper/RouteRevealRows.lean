import Paper.BandFlags

/-!
# Product law of the successful rows

SM 1900–1904 and 3304. The successful rows have a joint product law
before reducing to their binomial count. This applies at each fixed
vector of representatives, including an empty family.
-/
set_option autoImplicit false
namespace Paper.RouteReveal
open Finset FinalLayer Paper.BandFlags
open Paper.SingleSiteConcrete (patternWeight maskWeightOn succRows)
noncomputable section

variable {b N : ℕ}

private def rowMass (γ : ℝ) (f : Fin N → Bool) : ℝ :=
  ∏ c, if f c then γ else 1-γ

private theorem row_sum (γ : ℝ) (N : ℕ) (A : Finset (Fin b)) (r : Fin b) :
    (∑ f : Fin N → Bool, if ((∃ c, f c = true) ↔ r ∈ A) then rowMass γ f else 0) =
      if r ∈ A then 1-(1-γ)^N else (1-γ)^N := by
  have htotal : (∑ f : Fin N → Bool, rowMass γ f) = 1 := by
    unfold rowMass
    rw [← Fintype.prod_sum (fun (_ : Fin N) (a : Bool) => if a then γ else 1-γ)]
    exact prod_eq_one fun _ _ => by simp [Fintype.sum_bool]
  have hnone : (∑ f : Fin N → Bool, if ¬(∃ c, f c = true) then rowMass γ f else 0) =
      (1-γ)^N := by
    have he (f : Fin N → Bool) : ¬(∃ c, f c = true) ↔ f = fun _ => false := by
      simp [funext_iff]
    simp [he,rowMass]
  by_cases hr : r ∈ A
  · rw [if_pos hr,← hnone,← htotal,← sum_sub_distrib]
    refine sum_congr rfl fun f _ => ?_
    by_cases h : ∃ c, f c = true <;> simp [hr,h]
  · simpa only [hr,iff_false,if_false] using hnone

/-- The probability of a particular set of successful rows, without
forgetting their identities. -/
theorem success_pattern (γ : ℝ) (N : ℕ) (A : Finset (Fin b)) :
    (∑ pat : Fin b × Fin N → Bool, if succRows pat = A then patternWeight γ pat else 0) =
      maskWeight (1-(1-γ)^N) A := by
  let e := (Equiv.curry (Fin b) (Fin N) Bool).symm
  let f (r : Fin b) (v : Fin N → Bool) :=
    if ((∃ c, v c = true) ↔ r ∈ A) then rowMass γ v else 0
  have hrow (r : Fin b) : ∑ v, f r v = if r ∈ A then 1-(1-γ)^N else (1-γ)^N :=
    row_sum γ N A r
  rw [← Equiv.sum_comp e]
  calc
    _ = ∑ x : Fin b → Fin N → Bool, ∏ r, f r (x r) := by
      refine sum_congr rfl fun x _ => ?_
      have he : succRows (e x) = A ↔ ∀ r, ((∃ c, x r c = true) ↔ r ∈ A) := by
        simp only [Finset.ext_iff,succRows,mem_filter,mem_univ,true_and]
        rfl
      unfold f patternWeight
      rw [Fintype.prod_ite_zero,Fintype.prod_prod_type]
      by_cases h : succRows (e x) = A
      · rw [if_pos h,if_pos (he.mp h)]
        rfl
      · rw [if_neg h,if_neg (mt he.mpr h)]
    _ = _ := by
      rw [← Fintype.prod_sum f,prod_congr rfl (fun r _ => hrow r),Finset.prod_ite,
        filter_univ_mem,← sdiff_eq_filter,prod_const,prod_const,maskWeight,sub_sub_cancel]

/-- The interior mask has this same law for every exterior and every
injection of the row and column indices into the old region. -/
theorem success_rows {V : Type} [DecidableEq V] (γ : ℝ) (Y : Finset V)
    (rep : Fin b × Fin N → V) (hmem : ∀ q, rep q ∈ Y) (hinj : Function.Injective rep)
    (A : Finset (Fin b)) :
    (∑ S ∈ Y.powerset, if succRows (flags rep S) = A then maskWeightOn Y γ S else 0) =
      maskWeight (1-(1-γ)^N) A := by
  have h := maskWeightOn_flags γ Y rep hmem hinj (fun pat => if succRows pat = A then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  exact h.trans (success_pattern γ N A)

end
end Paper.RouteReveal
