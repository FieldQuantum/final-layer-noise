import Paper.EmpiricalRank

/-!
# SM S10. Exact TV on a retained Clifford record

The sum in the paper counts a half for each retained bit determined by
the full prefix but fair in the window. On every feasible string the
sampler loses a factor of two at exactly these sites. This gives the
probability of sampling an infeasible string without any assumption
about the transitions after an infeasible prefix.
-/

set_option autoImplicit false

namespace Paper.RouteClifford

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
open Paper.MainTheorems Paper.Empirical.Binary
noncomputable section

variable {L : ℕ} {p : (Site L → Bool) → ℝ}

/-- Sites whose deterministic constraint is lost by the window. -/
def misses (D : Submodule F (Site L → F)) (T : Finset (Site L)) (w : ℕ) :=
  T.filter fun i =>
    observedRank D (insert i (T ∩ pastOf i)) = observedRank D (T ∩ pastOf i) ∧
    observedRank D (insert i (retainedWindow T w i)) ≠ observedRank D (retainedWindow T w i)

private theorem realized {x : Site L → Bool} (hp : ∀ y, 0 ≤ p y)
    (sp : ∑ y, p y = 1) (hd : DiscreteSpectrum p) (hx : 0 < p x)
    (A : Finset (Site L)) (i : Site L) :
    condBitOn p A i x (x i) =
      if observedRank (directions p) (insert i A) = observedRank (directions p) A
      then 1 else 1 / 2 := by
  have h := conditional_rank hp sp hd A i hx
  cases he : x i
  · have hs := condBitOn_sum p A i x
    rw [Fintype.sum_bool] at hs
    simp only [he, oneBit, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h ⊢ <;> linarith
  · simpa only [he, oneBit, ↓reduceIte] using h

/-- At any positive retained record the two kernels assign the realized
bit the same mass, except for the change from one to one half. The padded
full string itself need not have positive probability. -/
theorem transition_dichotomy (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) (T : Finset (Site L)) (w : ℕ)
    {z : ↥T → Bool} (hz : 0 < marginalDist p T z) {i : Site L} (hi : i ∈ T) :
    let a := condBitOn p (T ∩ pastOf i) i (pad T z) (pad T z i)
    let b := condBitOn p (retainedWindow T w i) i (pad T z) (pad T z i)
    if i ∈ misses (directions p) T w then a = 1 ∧ b = 1 / 2 else a = b := by
  obtain ⟨x,hx,hpos⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ y ∈ univ.filter (agreeOn T (pad T z)), p y ≠ 0 from hz.ne')
  have ha := (mem_filter.mp hx).2
  have hf : agreeOn (T ∩ pastOf i) (pad T z) x :=
    fun j hj => ha j (mem_inter.mp hj).1
  have hb : retainedWindow T w i ⊆ T ∩ pastOf i :=
    inter_subset_inter Subset.rfl (windowOf_subset_pastOf w i)
  have hw : agreeOn (retainedWindow T w i) (pad T z) x := fun j hj => hf j (hb hj)
  have ht := realized hp sp hd (lt_of_le_of_ne (hp x) hpos.symm)
  dsimp only
  rw [condBitOn_congr hf, condBitOn_congr hw, ← ha i hi, ht, ht]
  simp only [misses, mem_filter, hi, true_and]
  by_cases he : observedRank (directions p) (insert i (retainedWindow T w i)) =
      observedRank (directions p) (retainedWindow T w i)
  · simp [he, rank_mono (directions p) hb i he]
  · simp [he]

/-- The retained bit statistic is half an integer, including for an empty
retained mask. -/
theorem half_count (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, bitError p T w i) = ((misses (directions p) T w).card : ℝ) / 2 := by
  rw [rank_sum hp sp hd]
  have h (A : Finset (Site L)) : (∑ _i ∈ A, (1 : ℝ) / 2) = (A.card : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  rw [← h, misses, sum_filter]
  rfl

/-- On the true support every omitted constraint costs a factor of one half.
No independence of the constraint violations is needed. -/
theorem support_ratio (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) (T : Finset (Site L)) (w : ℕ)
    {z : ↥T → Bool} (hz : 0 < marginalDist p T z) :
    rowSampler p T w z =
      (1 / 2 : ℝ) ^ (misses (directions p) T w).card * marginalDist p T z := by
  have he := exact_prefix_prod hp sp T (L * L) le_rfl (pad T z)
  rw [prefixSites_full, inter_univ] at he
  have hfilter : T.filter (fun i => i ∈ misses (directions p) T w) =
      misses (directions p) T w := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (show misses (directions p) T w ⊆ T from
      filter_subset _ _)]
  rw [rowSampler, marginalDist, ← he, ← prod_const, ← hfilter, prod_filter,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h := transition_dichotomy hp sp hd T w hz hi
  dsimp only at h
  split_ifs at h ⊢
  · rw [h.1, h.2, mul_one]
  · rw [one_mul, h]

private theorem outside_mass {X : Type} [Fintype X] {P Q : X → ℝ}
    (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (sq : ∑ x, Q x = 1) {c : ℝ} (hc : c ≤ 1)
    (h : ∀ x, 0 < P x → Q x = c * P x) :
    tv P Q = (∑ x ∈ univ.filter (fun x => P x = 0), Q x) ∧ tv P Q = 1 - c := by
  have he (x : X) : Q x * shortfall P Q x = if P x = 0 then Q x else 0 := by
    rw [weighted_shortfall hp hq]
    rcases (hp x).eq_or_lt with hz | hx
    · rw [if_pos hz.symm, ← hz, zero_sub, abs_neg, abs_of_nonneg (hq x)]
      ring
    · have hl := (h x hx).le.trans (mul_le_of_le_one_left hx.le hc)
      rw [if_neg hx.ne', abs_of_nonneg (sub_nonneg.mpr hl)]
      ring
  have ht : tv P Q = (∑ x ∈ univ.filter (fun x => P x = 0), Q x) := by
    rw [← likelihood_tv hp hq sp sq, Paper.ObservableMean.mean, sum_filter]
    exact sum_congr rfl fun x _ => he x
  have hm (x : X) : (if P x = 0 then Q x else 0) = Q x - c * P x := by
    rcases (hp x).eq_or_lt with hz | hx
    · rw [← hz, if_pos rfl, mul_zero, sub_zero]
    · rw [if_neg hx.ne', h x hx, sub_self]
  refine ⟨ht, ?_⟩
  rw [ht, sum_filter]
  simp only [hm, sum_sub_distrib, ← mul_sum, sq, sp, mul_one]

/-- Exact retained TV is the probability that the window sampler violates
at least one of the projected support constraints. This identity holds for
one fixed law and mask, before mixing over masks or circuit noise. -/
theorem retained_tv (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (rowSampler p T w) =
        (∑ z ∈ univ.filter (fun z => marginalDist p T z = 0), rowSampler p T w z) ∧
      tv (marginalDist p T) (rowSampler p T w) =
        1 - (1 / 2 : ℝ) ^ (misses (directions p) T w).card :=
  outside_mass (sampler_marginalDist_nonneg hp T) (sampler_marginalDist_sum_one sp T)
    (rowSampler_nonneg hp T w) (rowSampler_sum_one hp sp T w)
    (pow_le_one₀ (by norm_num) (by norm_num)) (fun _ => support_ratio hp sp hd T w)

end
end Paper.RouteClifford
