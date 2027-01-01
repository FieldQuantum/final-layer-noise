import Paper.BandChainCompare

/-!
# A retained TV bound controls the conditional prediction error

The observed law is the product of its exact past conditionals in row
order. The competing law uses truncated histories. At a single step
the mean absolute spin discrepancy is bounded by the sum of the L¹
errors before and after the step. Both are bounded by the full L¹ error.
-/

set_option autoImplicit false
namespace Paper.ReviewS8square
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.BandChain
noncomputable section

/-- Compare two unnormalized binary transitions. -/
theorem bit_reverse {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q ∧ q ≤ 1) (b r : ℝ) :
    let c := ∑ t : Bool, |a * bit r t - b * bit q t|
    |a-b| ≤ c ∧ a * |(2*r-1) - (2*q-1)| ≤ |a-b| + c := by
  intro c
  constructor
  · have h := abs_sum_le_sum_abs (fun t : Bool => a * bit r t - b * bit q t) univ
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ t, bit r t) = 1 by simp [bit], show (∑ t, bit q t) = 1 by simp [bit],
      mul_one, mul_one] at h
    exact h
  · have hbit : (∑ t, |bit r t - bit q t|) = |(2*r-1) - (2*q-1)| := by
      have h := tv_bit r q
      unfold tv at h
      linarith
    have hb (t : Bool) : 0 ≤ bit q t := by
      cases t
      · exact hq.1
      · exact sub_nonneg.mpr hq.2
    rw [← hbit, Finset.mul_sum]
    calc
      _ ≤ ∑ t : Bool, (|a-b| * bit q t + |a * bit r t - b * bit q t|) := by
        apply sum_le_sum
        intro t _
        have h := abs_sub_le (a * bit r t) (b * bit q t) (a * bit q t)
        rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (hb t),
          abs_sub_comm b a, add_comm] at h
        exact h
      _ = _ := by
        rw [sum_add_distrib, ← Finset.mul_sum, show (∑ t, bit q t) = 1 by simp [bit], mul_one]

variable {V : Type} [DecidableEq V] [Fintype V] {p : (V → Bool) → ℝ}
  {A : Finset V} {i : V} {q : V → (V → Bool) → ℝ}

/-- Prefix L¹ errors increase, and two consecutive prefix errors control
the transition error under the original, untruncated distribution. -/
theorem prefix_step (hp : ∀ x, 0 ≤ p x) (hi : i ∉ A)
    (hprev : ∀ j ∈ A, Reads A (q j)) (hqi : Reads A (q i))
    (hbound : ∀ x, 0 ≤ q i x ∧ q i x ≤ 1) :
    let e := fun D => l1 D (marginalOn p D) (factors D q)
    e A ≤ e (insert i A) ∧ shift p A i (q i) ≤ e A + e (insert i A) := by
  intro e
  let f := marginalOn p A
  let g := factors A q
  let r := condFalseOn p A i
  let c (x : V → Bool) := ∑ t, |f x * bit (r x) t - g x * bit (q i x) t|
  have hf : Reads A f := fun _ _ h => marginalOn_congr h
  have hg : Reads A g := factors_reads Subset.rfl hprev
  have hr : Reads A r := fun _ _ h => condFalseOn_congr h
  have hc : e (insert i A) = records A c := by
    have he (x : V → Bool) : marginalOn p (insert i A) x =
        f x * bit (r x) (x i) := (marginalOn_mul_condBitOn hp A i x).symm
    have he' (x : V → Bool) : factors (insert i A) q x =
        g x * bit (q i x) (x i) := by rw [factors, prod_insert hi, mul_comm]; rfl
    unfold e l1
    rw [records_insert hi]
    apply congrArg (records A)
    funext x
    apply sum_congr rfl
    intro b _
    have h := reads_update hi x b
    rw [he, he', ← hf h, ← hg h, ← hr h, ← hqi h, Function.update_self]
  have hf' : Reads A (fun x => |condSpinOn p A i x - (2 * q i x - 1)|) := by
    intro x y h
    dsimp only
    rw [condSpinOn_congr h,hqi h]
  rw [hc, shift, ← records_marginal p A hf']
  constructor
  · exact records_mono A fun x => (bit_reverse (marginalOn_nonneg hp A x)
      (hbound x) (g x) (r x)).1
  · unfold e l1
    rw [← records_add]
    exact records_mono A fun x => (bit_reverse (marginalOn_nonneg hp A x)
      (hbound x) (g x) (r x)).2

section Row
variable {L t : ℕ} {p : (Site L → Bool) → ℝ}

/-- Compare the ideal marginal and the growing row sampler at time t. -/
def prefixError (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w t : ℕ) : ℝ :=
  let A := T ∩ prefixSites L t
  l1 A (marginalOn p A) (factors A fun i => condFalseOn p (retainedWindow T w i) i)

theorem row_step (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ) (ht : t < L*L) :
    prefixError p T w t ≤ prefixError p T w (t+1) ∧
    deltaSite p T w (rowMajor L ⟨t,ht⟩) ≤ prefixError p T w t + prefixError p T w (t+1) := by
  let i := rowMajor L ⟨t,ht⟩
  let A := T ∩ prefixSites L t
  let q := fun j : Site L => condFalseOn p (retainedWindow T w j) j
  unfold prefixError deltaSite
  dsimp only
  rw [prefixSites_succ ht]
  by_cases hi : i ∈ T
  · rw [if_pos hi,inter_insert_of_mem hi,pastOf_eq_prefixSites ht]
    have hni : i ∉ A := by simp [A,prefixSites,i]
    have hread (j : Site L) (hj : ((rowMajor L).symm j).val ≤ t) : Reads A (q j) := by
      intro x y h
      apply condFalseOn_congr
      intro v hv
      have he := (mem_filter.mp (windowOf_subset_pastOf w j (mem_inter.mp hv).2)).2
      exact h v (mem_inter.mpr ⟨(mem_inter.mp hv).1,
        mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le he hj⟩⟩)
    exact prefix_step hp hni
      (fun j hj => hread j (mem_filter.mp (mem_inter.mp hj).2).2.le)
      (hread i (by simp [i])) (condFalseOn_bounds hp _ _)
  · rw [if_neg hi,inter_insert_of_not_mem hi]
    exact ⟨le_rfl,add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (sum_nonneg fun _ _ => abs_nonneg _)⟩

theorem prefix_le_full (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ)
    (ht : t ≤ L*L) : prefixError p T w t ≤ 2 * tv (marginalDist p T) (rowSampler p T w) := by
  have h (m : ℕ) (hm : t ≤ m) (hLm : m ≤ L*L) :
      prefixError p T w t ≤ prefixError p T w m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih (by omega)).trans (row_step hp T w hLm).1
  refine (h _ ht le_rfl).trans_eq ?_
  rw [prefixError,prefixSites_full,inter_univ,tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

/-- The physical conditional spin shift is controlled at every retained
site. The discarded-site contribution is zero by definition. -/
theorem deltaSite_le_tv (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    deltaSite p T w i ≤ 4 * tv (marginalDist p T) (rowSampler p T w) := by
  let k := (rowMajor L).symm i
  have h := (row_step hp T w k.isLt).2
  rw [show rowMajor L ⟨k.val,k.isLt⟩ = i from (rowMajor L).apply_symm_apply i] at h
  exact h.trans ((add_le_add (prefix_le_full hp T w k.isLt.le)
    (prefix_le_full hp T w k.isLt)).trans_eq (by ring))

end Row
end
end Paper.ReviewS8square
