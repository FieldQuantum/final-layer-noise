import Paper.BandChainRecords

/-!
# Exact conditional factorization in any site order

The order can be changed inside a band even when a conditioning event has
probability zero. Equality is asserted after multiplication by the true
earlier-history weight, which is exactly how the comparison uses the laws.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Sampler
noncomputable section

variable {V : Type} {n : ℕ}

/-- Remove the last element in a given order to perform induction on a finite band. -/
theorem orderInduct [DecidableEq V] (e : Fin n ≃ V) {motive : Finset V → Prop}
    (D : Finset V) (base : motive ∅)
    (step : ∀ (i : V) (A : Finset V), i ∉ A →
      (∀ j ∈ A, e.symm j < e.symm i) → motive A → motive (insert i A)) : motive D := by
  refine Finset.strongInductionOn D ?_
  intro D ih
  rcases D.eq_empty_or_nonempty with h | h
  · exact h.symm ▸ base
  obtain ⟨i,hi,hmax⟩ := D.exists_max_image e.symm h
  have hlt (j : V) (hj : j ∈ D.erase i) : e.symm j < e.symm i := by
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (hmax j hj') (fun he => hne (e.symm.injective he))
  simpa only [insert_erase hi] using
    step i (D.erase i) (by simp) hlt (ih _ (erase_ssubset hi))

/-- A product of successive binary kernels, given as their probabilities of false. -/
def factors (D : Finset V) (q : V → (V → Bool) → ℝ) (x : V → Bool) : ℝ :=
  ∏ i ∈ D, bit (q i x) (x i)

variable [DecidableEq V] [Fintype V]

/-- The fixed conditioning set W followed by the part of D preceding i. -/
def seen (e : Fin n ≃ V) (W D : Finset V) (i : V) : Finset V :=
  W ∪ (D ∩ (univ.filter fun j => e.symm j < e.symm i))

theorem seen_subset (e : Fin n ≃ V) (W D : Finset V) (i : V) :
    seen e W D i ⊆ W ∪ D := union_subset_union Subset.rfl inter_subset_left

theorem seen_last {e : Fin n ≃ V} {D : Finset V} {i : V}
    (hlast : ∀ j ∈ D, e.symm j < e.symm i) (W : Finset V) :
    seen e W (insert i D) i = W ∪ D := by
  have h : insert i D ∩ (univ.filter fun j => e.symm j < e.symm i) = D := by
    ext j
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨rfl | h, hl⟩
      · exact (lt_irrefl _ hl).elim
      · exact h
    · exact fun hj => ⟨Or.inr hj, hlast j hj⟩
  rw [seen, h]

theorem seen_earlier {e : Fin n ≃ V} {i j : V}
    (hji : e.symm j < e.symm i) (W D : Finset V) :
    seen e W (insert i D) j = seen e W D j := by
  unfold seen
  rw [insert_inter_of_not_mem]
  exact fun h => not_lt_of_ge hji.le (mem_filter.mp h).2

/-- Exact conditional kernel on D, reading W and the ordered prefix in D. -/
def conditional (p : (V → Bool) → ℝ) (e : Fin n ≃ V)
    (W D : Finset V) (x : V → Bool) : ℝ :=
  factors D (fun i => condFalseOn p (seen e W D i) i) x

theorem conditional_insert (p : (V → Bool) → ℝ) {e : Fin n ≃ V} {D : Finset V} {i : V}
    (hi : i ∉ D) (hlast : ∀ j ∈ D, e.symm j < e.symm i) (W : Finset V) (x : V → Bool) :
    conditional p e W (insert i D) x =
      conditional p e W D x * condBitOn p (W ∪ D) i x (x i) := by
  unfold conditional factors condBitOn
  dsimp only
  rw [prod_insert hi, seen_last hlast W, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [seen_earlier (hlast j hj)]

theorem conditional_exact {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (e : Fin n ≃ V) (W D : Finset V) (x : V → Bool) :
    marginalOn p W x * conditional p e W D x = marginalOn p (W ∪ D) x := by
  induction D using orderInduct e with
  | base => simp [conditional, factors]
  | step i A hi hlast ih =>
    rw [conditional_insert p hi hlast, ← mul_assoc, ih, union_insert]
    exact marginalOn_mul_condBitOn hp _ _ _

/-- Reorder an exact conditional inside a longer true history. A zero-mass
W record has zero mass also under the finer record H. -/
theorem change_order {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (e e' : Fin n ≃ V) {H W : Finset V} (hW : W ⊆ H)
    (D : Finset V) (x : V → Bool) :
    marginalOn p H x * conditional p e W D x =
      marginalOn p H x * conditional p e' W D x := by
  by_cases hzero : marginalOn p W x = 0
  · have hle : marginalOn p H x ≤ marginalOn p W x := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hy => mem_filter.mpr ⟨mem_univ _, fun v hv => (mem_filter.mp hy).2 v (hW hv)⟩)
        (fun y _ _ => hp y)
    have hz := le_antisymm (hle.trans_eq hzero) (marginalOn_nonneg hp H x)
    rw [hz, zero_mul, zero_mul]
  have he : conditional p e W D x = conditional p e' W D x := by
    apply mul_left_cancel₀ hzero
    rw [conditional_exact hp, conditional_exact hp]
  rw [he]

theorem conditional_nonneg {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (e : Fin n ≃ V) (W D : Finset V) (x : V → Bool) :
    0 ≤ conditional p e W D x :=
  prod_nonneg fun i _ => condBitOn_nonneg hp (seen e W D i) i x (x i)

omit [Fintype V] [DecidableEq V] in
theorem factors_reads {D H : Finset V} {q : V → (V → Bool) → ℝ}
    (hD : D ⊆ H) (hq : ∀ i ∈ D, Reads H (q i)) :
    Reads H (factors D q) := by
  intro x y h
  unfold factors
  apply prod_congr rfl
  intro i hi
  rw [hq i hi h, h i (hD hi)]

theorem conditional_reads (p : (V → Bool) → ℝ)
    (e : Fin n ≃ V) (W D : Finset V) :
    Reads (W ∪ D) (conditional p e W D) :=
  factors_reads subset_union_right (fun i _ =>
    Reads.mono (fun _ _ h => condFalseOn_congr h) (seen_subset e W D i))

/-- The exact prefix-weight identity S6b, valid for any order on D and
any statistic of the fixed window and the generated prefix. -/
theorem prefix_weight {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {H W D : Finset V} (hW : W ⊆ H) (hD : Disjoint H D)
    (e : Fin n ≃ V) {f : (V → Bool) → ℝ} (hf : Reads (W ∪ D) f) :
    records (H ∪ D) (fun x => marginalOn p H x * conditional p e W D x * f x) =
      ∑ x, p x * f x :=
  records_conditional hW hD (conditional_reads p e W D) hf (conditional_exact hp e W D)

end
end Paper.BandChain
