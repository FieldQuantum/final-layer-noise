import Paper.RouteEstimatesDelta

/-!
# SM S10. Histories with small conditional probability

Fix the earlier data A and inspect the B bits of a prefix. The total
probability of those prefixes whose conditional probability is at most
ε is at most 2 to the number of bits in B times ε. This argument permits
A and B to overlap and needs no lower bound on positive probabilities.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.Sampler Paper.ObservableMean Paper.MainTheorems
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {P : (V → Bool) → ℝ} {ε : ℝ}

private theorem fiber_le (hp : ∀ x, 0 ≤ P x) (hε : 0 ≤ ε) (A B : Finset V)
    (f : (V → Bool) → ℝ) (hf : ∀ x, f x ≤ 1)
    (off : ∀ x, ε * marginalOn P A x < marginalOn P (A ∪ B) x → f x = 0)
    (b : (↥A → Bool) × (↥B → Bool)) :
    (∑ x ∈ univ.filter (fun x => (Sampler.restrict A x,Sampler.restrict B x) = b),
      P x * f x) ≤ ε * marginalDist P A b.1 := by
  let F := univ.filter (fun x => (Sampler.restrict A x,Sampler.restrict B x) = b)
  by_cases h : ∀ x ∈ F, f x = 0
  · rw [sum_eq_zero (fun x hx => mul_eq_zero_of_right _ (h x hx))]
    exact mul_nonneg hε (sampler_marginalDist_nonneg hp A _)
  push_neg at h
  obtain ⟨x,hx,hf'⟩ := h
  have hx' : (Sampler.restrict A x,Sampler.restrict B x) = b := (mem_filter.mp hx).2
  have hi : F ⊆ univ.filter (agreeOn (A ∪ B) x) := by
    intro y hy
    have hy' : (Sampler.restrict A y,Sampler.restrict B y) =
        (Sampler.restrict A x,Sampler.restrict B x) := (mem_filter.mp hy).2.trans hx'.symm
    refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
    rcases mem_union.mp hj with hA|hB
    · exact congrFun (congrArg Prod.fst hy') ⟨j,hA⟩
    · exact congrFun (congrArg Prod.snd hy') ⟨j,hB⟩
  have he : marginalOn P A x = marginalDist P A b.1 := by
    rw [← hx',marginalDist]
    exact marginalOn_congr fun i hi => by simp [pad,Sampler.restrict,hi]
  calc
    _ ≤ ∑ y ∈ F, P y := sum_le_sum fun y _ => mul_le_of_le_one_right (hp y) (hf y)
    _ ≤ marginalOn P (A ∪ B) x :=
      sum_le_sum_of_subset_of_nonneg hi (fun y _ _ => hp y)
    _ ≤ ε * marginalOn P A x := le_of_not_gt fun h => hf' (off x h)
    _ = _ := by rw [he]

theorem rare_prefix (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (hε : 0 ≤ ε)
    (A B : Finset V) (f : (V → Bool) → ℝ) (hf : ∀ x, f x ≤ 1)
    (off : ∀ x, ε * marginalOn P A x < marginalOn P (A ∪ B) x → f x = 0) :
    mean P f ≤ (2:ℝ)^B.card * ε := by
  rw [mean,← sum_fiberwise univ (fun x : V → Bool =>
    (Sampler.restrict A x,Sampler.restrict B x))]
  refine (sum_le_sum fun b _ => fiber_le hp hε A B f hf off b).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,nsmul_eq_mul,← mul_sum,sampler_marginalDist_sum_one sp,mul_one]
  norm_cast

/-- The perturbation need only be bounded and agree with the exact
conditional outside the exceptional prefix event. -/
theorem guarded_prediction (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (hε : 0 ≤ ε)
    (A B : Finset V) (i : V) (g : (V → Bool) → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (agree : ∀ x, ε * marginalOn P A x < marginalOn P (A ∪ B) x →
      g x = condBitOn P (A ∪ B) i x true) :
    mean P (fun x => |g x - condBitOn P (A ∪ B) i x true|) ≤ (2:ℝ)^B.card * ε := by
  refine rare_prefix hp sp hε A B _ (fun x => ?_) (fun x h => by simp [agree x h])
  have hb := condFalseOn_bounds hp (A ∪ B) i x
  have hx := hg x
  simp only [condBitOn,FinalLayer.bit,ite_true]
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

end
end Paper.RouteEstimates
