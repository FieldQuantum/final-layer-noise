import Paper.ShallowMomentLayer

/-! # The first matching and the six single-site continuations
A nonidentity test on a pair has fifteen equiprobable predecessors. Six of
them are single-site Paulis, three on each endpoint.
-/
set_option autoImplicit false
namespace Paper.ShallowMoment
open Finset FinalLayer Paper.AllToAll
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V]

/-- The zero input has exactly three surviving nonidentity terms on the
first incident pair, corresponding to ZI, IZ and ZZ. -/
theorem first (M : Layer V) (i : V) {a : PLabel} (ha : a ≠ 0) :
    pauliRun M.val.toList (productOn univ zeroSite) (marked i a) = 1/5 := by
  obtain ⟨e,he,ht⟩ := (layer_perfect M).covers i (mem_univ _)
  have hp := ((layer_perfect M).proper e he).1.ne
  have hrest : productOn (rest univ e.1 e.2) zeroSite (marked i a) = 1 := by
    refine prod_eq_one fun j hj => ?_
    have hn : ¬ touches e j := fun h =>
      h.elim (mem_rest.mp hj).2.1 (mem_rest.mp hj).2.2
    rw [marked_supported ht _ _ hn]
    norm_num [zeroSite]
  have hz : ∑ b, zeroSite b = 2 := by
    rw [Fin.sum_univ_four]
    norm_num [zeroSite,show (1:PLabel) ≠ 3 by decide,show (2:PLabel) ≠ 0 by decide,
      show (2:PLabel) ≠ 3 by decide]
  rw [matching_local M he _ _ (marked_supported ht _),pauliUpdate_product hp
    (mem_univ _) (mem_univ _) zeroSite (by norm_num [zeroSite]) hz]
  dsimp only
  rw [hrest,mul_one,pairValue,if_neg (marked_active ht ha)]

omit [Fintype V] in
theorem write_marked {e : V × V} (he : e.1 ≠ e.2) (p : Word V)
    (hs : ∀ j, ¬ touches e j → p j = 0) (b : PLabel) :
    writePair p e (b,0) = marked e.1 b ∧ writePair p e (0,b) = marked e.2 b := by
  constructor <;> funext j
  · by_cases hx : j = e.1
    · simp [writePair,marked,hx]
    by_cases hy : j = e.2
    · simp [writePair,marked,hx,hy,he.symm]
    simp [writePair,marked,hx,hy,hs j (by simp [touches,hx,hy])]
  · by_cases hx : j = e.1
    · simp [writePair,marked,hx,he]
    by_cases hy : j = e.2
    · simp [writePair,marked,hx,hy,he.symm]
    simp [writePair,marked,hx,hy,hs j (by simp [touches,hx,hy])]

/-- Only nonnegativity and the preceding one-site bounds are needed.
There is no hypothesis of independence among the earlier Pauli values. -/
theorem step (M : Layer V) {f : Word V → ℝ} (hf : ∀ p, 0 ≤ f p) {c : ℝ}
    (hl : ∀ j b, b ≠ 0 → c ≤ f (marked j b)) (i : V) {a : PLabel} (ha : a ≠ 0) :
    (2/5) * c ≤ pauliRun M.val.toList f (marked i a) := by
  obtain ⟨e,he,ht⟩ := (layer_perfect M).covers i (mem_univ _)
  have hp := ((layer_perfect M).proper e he).1.ne
  have hw := write_marked hp _ (marked_supported ht a)
  let T := univ.filter (fun b : PairLabel => b ≠ (0,0) ∧ (b.1 = 0 ∨ b.2 = 0))
  have hc : T.card = 6 := by decide
  rw [matching_local M he _ _ (marked_supported ht _),pauliUpdate_local _ hp]
  calc
    _ = ∑ _ ∈ T, (1/15) * c := by rw [sum_const,hc,nsmul_eq_mul]; norm_num; ring
    _ ≤ ∑ b ∈ T, pairKernel (readPair (marked i a) e) b *
         f (writePair (marked i a) e b) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨hn,hb⟩ := (mem_filter.mp hb).2
      rw [pairKernel,if_neg (marked_active ht ha),if_neg hn]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases b with ⟨x,y⟩
      change x = 0 ∨ y = 0 at hb
      rcases hb with rfl | rfl
      · rw [(hw y).2]
        exact hl _ _ (fun hy => hn (by rw [hy]))
      · rw [(hw x).1]
        exact hl _ _ (fun hx => hn (by rw [hx]))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (kernel_nonneg _ _) (hf _))

end
end Paper.ShallowMoment
