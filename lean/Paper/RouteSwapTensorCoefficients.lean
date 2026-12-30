import Paper.ReviewSlideWordParts
import Paper.ShellCutCoefficient

/-!
# The coefficient comparison in each rectangle before taking any traces

A part of a Pauli word is extended by identities on all other boxes. To
verify the expansion of a single local factor, put the identity on every
other output box in the unrestricted expansion. All other factors then
stay at the identity, including when a box contains no gates.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.ShellCut Paper.ReviewSlide.Words
open scoped Classical
noncomputable section

variable {r : ℕ} {V : Type} [DecidableEq V] [Fintype V] (tag : V → Fin r)
  (U : Finset V) (e : ℕ → V × V)

def free (i : Fin r) (q : Part tag i) : ℝ := relaxed U q.val

private theorem vacuum_pauli (t : ℕ) (i : Fin r) (q : Part tag i) (hq : ∀ x, q.val x = 0) :
    coeff tag (free tag U) e t i q = 1 := by
  induction t with
  | zero => simp [coeff,free,relaxed,relaxedSite,hq]
  | succ t ih =>
    simp only [coeff]
    rw [sum_eq_single_of_mem q (mem_univ _),ih]
    · simp [Paper.ReviewSlide.Words.kernel,layerKernel,readPair,hq,pairKernel]
    intro p _ hp
    rw [Paper.ReviewSlide.Words.kernel]
    split
    · have hz : layerKernel {e t} p.val q.val = 0 := by
        by_contra hn
        obtain ⟨x,hx⟩ := Function.ne_iff.mp (show p.val ≠ q.val from fun h => hp (Subtype.ext h))
        obtain ⟨y,_,hy⟩ := successor_site (lt_of_le_of_ne (layer_positive _ _ _) (Ne.symm hn)) x
          (by simpa [hq] using hx)
        exact hy (hq y)
      rw [hz,mul_zero]
    rw [mul_zero]

private theorem vacuum_swap (t : ℕ) (i : Fin r) (h : ∀ x ∈ region tag i, x ∉ U)
    (H : Piece tag i) :
    localWeight tag U e t i H = if H.val = ∅ then 1 else 0 := by
  induction t generalizing H with
  | zero =>
    rw [localWeight,partSeed]
    split
    · rename_i he
      exact prod_eq_one fun x hx => by simp [factorSeed,color,he,h x hx]
    rename_i he
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    have hr := mem_powerset.mp H.property hx
    exact prod_eq_zero hr (by simp [factorSeed,color,hx,h x hr])
  | succ t ih =>
    let empty : Piece tag i := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    simp only [localWeight]
    rw [sum_eq_single_of_mem empty (mem_univ _),ih]
    · have he : empty = H ↔ H.val = ∅ := by simp [empty,Subtype.ext_iff,eq_comm]
      simp only [partKernel,he,labelWeight,moveSwap,show empty.val = ∅ from rfl,
        not_mem_empty,iff_self,if_true,one_mul]
      simp [eq_comm]
    intro S _ hs
    have hS : S.val ≠ ∅ := fun hS => hs (Subtype.ext hS)
    rw [ih,if_neg hS,zero_mul]

private theorem isolate_pauli (t : ℕ) (i : Fin r) (q : Part tag i) :
    coeff tag (free tag (sectionOf tag U i).val) e t i q = coeff tag (free tag U) e t i q := by
  induction t generalizing q with
  | zero =>
    simp only [coeff,free,relaxed]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : tag x = i
    · simp [color,sectionOf,hx]
    simp [relaxedSite,q.property x hx]
  | succ t ih =>
    simp only [coeff,ih]

private theorem isolate_swap (t : ℕ) (i : Fin r) (H : Piece tag i) :
    localWeight tag (sectionOf tag U i).val e t i H = localWeight tag U e t i H := by
  induction t generalizing H with
  | zero =>
    rw [localWeight,localWeight,partSeed,partSeed]
    exact prod_congr rfl fun x hx => by simp [color,sectionOf,(mem_filter.mp hx).2]
  | succ t ih =>
    simp only [localWeight,ih]

omit [DecidableEq V] [Fintype V] in
private theorem isolate_word (i : Fin r) (q : Part tag i) :
    splitWord tag q.val i = q := by
  apply Subtype.ext
  funext x
  by_cases hx : tag x = i
  · simp [splitWord,hx]
  simp [splitWord,hx,q.property x hx]

omit [DecidableEq V] [Fintype V] in
private theorem other_word (i : Fin r) (q : Part tag i) (j : Fin r) (hj : j ≠ i) (x : V) :
    (splitWord tag q.val j).val x = 0 := by
  by_cases hx : tag x = j
  · simp [splitWord,hx,q.property x (hx ▸ hj : tag x ≠ i)]
  simp [splitWord,hx]

/-- Exact relaxed Pauli coefficient computed from the swap histories of this
rectangle alone, for an arbitrary interleaving of the rectangular lists. -/
theorem free_expansion (t : ℕ) (proper : ∀ k < t, (e k).1 ≠ (e k).2)
    (inside : ∀ k < t, tag (e k).1 = tag (e k).2) (i : Fin r) (q : Part tag i) :
    coeff tag (free tag U) e t i q =
    ∑ H, localWeight tag U e t i H * swapCoeff H.val q.val := by
  let A := (sectionOf tag U i).val
  let E : ℕ → Matching V := fun k => {e k}
  have h := separated_expansion tag A e E t (fun k hk => ⟨proper k hk,rfl⟩) inside q.val
  rw [split_evolve tag _ (free tag A) (allowed tag A) e t inside q.val] at h
  simp_rw [Paper.ReviewSlide.Words.split_swap tag (assemble tag _) q.val,
    section_assemble,← prod_mul_distrib] at h
  have hm : (∏ j, ∑ H, localWeight tag A e t j H *
      swapCoeff H.val (splitWord tag q.val j).val) =
      ∑ H : ∀ j, Piece tag j, ∏ j, localWeight tag A e t j (H j) *
        swapCoeff (H j).val (splitWord tag q.val j).val := Fintype.prod_sum _
  rw [← hm] at h
  have hp (j : Fin r) (_ : j ∈ (univ : Finset (Fin r))) (hj : j ≠ i) :
      coeff tag (free tag A) e t j (splitWord tag q.val j) = 1 :=
    vacuum_pauli tag A e t j _ (other_word tag i q j hj)
  have hs (j : Fin r) (_ : j ∈ (univ : Finset (Fin r))) (hj : j ≠ i) :
      (∑ H, localWeight tag A e t j H * swapCoeff H.val (splitWord tag q.val j).val) = 1 := by
    have ha : ∀ x ∈ region tag j, x ∉ A := fun x hx hx' =>
      hj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
    let empty : Piece tag j := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    rw [sum_eq_single_of_mem empty (mem_univ _)]
    · rw [vacuum_swap tag A e t j ha]
      simp [empty,swapCoeff,other_word tag i q j hj]
    intro H _ hH
    rw [vacuum_swap tag A e t j ha,if_neg (show H.val ≠ ∅ from fun hh =>
      hH (Subtype.ext hh)),zero_mul]
  rw [prod_eq_single_of_mem i (mem_univ _) hp,prod_eq_single_of_mem i (mem_univ _) hs,
    isolate_word tag i q] at h
  simpa only [A,isolate_pauli,isolate_swap] using h

variable (c : ∀ i, Part tag i → ℝ)

theorem coeff_bounds (hc : ∀ i p, 0 ≤ c i p ∧ c i p ≤ free tag U i p)
    (t : ℕ) (i : Fin r) (q : Part tag i) :
    0 ≤ coeff tag c e t i q ∧ coeff tag c e t i q ≤ coeff tag (free tag U) e t i q := by
  induction t generalizing q with
  | zero => exact hc i q
  | succ t ih =>
    have hk (p : Part tag i) : 0 ≤ kernel tag (e t) i p q := by
      rw [Paper.ReviewSlide.Words.kernel]
      split
      · exact layer_positive _ _ _
      split <;> norm_num
    rw [coeff,coeff]
    exact ⟨sum_nonneg fun p _ => mul_nonneg (ih p).1 (hk p),
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (ih p).2 (hk p)⟩

/-- Each box keeps the labels containing an input word of positive restricted
coefficient. No particular choice of witness is counted. -/
def retained (i : Fin r) : Finset (Piece tag i) :=
  univ.filter fun H => ∃ p, 0 < c i p ∧ wordSupport p.val ⊆ H.val

theorem mem_retained (i : Fin r) (H : Piece tag i) :
    H ∈ retained tag c i ↔ ∃ p, 0 < c i p ∧ wordSupport p.val ⊆ H.val := by
  simp [retained]

theorem local_comparison (hc : ∀ i p, 0 ≤ c i p ∧ c i p ≤ free tag U i p)
    (t : ℕ) (proper : ∀ k < t, (e k).1 ≠ (e k).2)
    (inside : ∀ k < t, tag (e k).1 = tag (e k).2) (i : Fin r) (q : Part tag i) :
    let b := coeff tag c e t
    0 ≤ b i q ∧ b i q ≤
      ∑ H ∈ retained tag b i, localWeight tag U e t i H * swapCoeff H.val q.val := by
  intro b
  obtain ⟨hn,hb⟩ := coeff_bounds tag U e c hc t i q
  refine ⟨hn,?_⟩
  rcases le_or_gt (b i q) 0 with hq|hq
  · exact hq.trans (sum_nonneg fun H _ => mul_nonneg (local_nonneg _ _ _ _ _ _)
      (by rw [coeff_indicator]; split <;> positivity))
  refine hb.trans_eq ((free_expansion tag U e t proper inside i q).trans ?_)
  symm
  refine sum_subset (subset_univ _) fun H _ hH => ?_
  have hs : ¬ wordSupport q.val ⊆ H.val := fun hu =>
    hH ((mem_retained tag b i H).mpr ⟨q,hq,hu⟩)
  rw [coeff_indicator,if_neg hs,mul_zero]

/-- Multiply the restricted bounds before any trace pairing, with a separate
retained set and a separate swap coefficient for each rectangle. -/
theorem product_comparison (hc : ∀ i p, 0 ≤ c i p ∧ c i p ≤ free tag U i p)
    (t : ℕ) (proper : ∀ k < t, (e k).1 ≠ (e k).2)
    (inside : ∀ k < t, tag (e k).1 = tag (e k).2) (q : ∀ i, Part tag i) :
    let b := coeff tag c e t
    0 ≤ (∏ i, b i (q i)) ∧
    (∏ i, b i (q i)) ≤ ∑ H ∈ goodChoices (retained tag b),
      (∏ i, localWeight tag U e t i (H i)) * ∏ i, swapCoeff (H i).val (q i).val := by
  intro b
  have h i := local_comparison tag U e c hc t proper inside i (q i)
  refine ⟨prod_nonneg fun i _ => (h i).1,?_⟩
  simp_rw [← prod_mul_distrib]
  rw [choices_product (fun i H => localWeight tag U e t i H * swapCoeff H.val (q i).val)]
  exact prod_le_prod (fun i _ => (h i).1) (fun i _ => (h i).2)

end
end Paper.RouteSwapTensor
