import Paper.ReviewTensorGrid

/-!
# Cumulative probabilities and the actual four integer cuts

The five-label decoder tests the same word four times. We use its
order of the five labels, including choices of probability zero.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset MeasureTheory FinalLayer Paper.ReviewTensor
open Paper.LabelWords (Label choose)

section Cumulative
variable {m : ℕ} {p q : Fin (m+1) → ℝ}

def cuts {A : Type} [AddCommMonoid A] (p : Fin (m+1) → A) (j : Fin m) : A :=
  ∑ i ∈ Iic j.castSucc, p i

theorem cuts_mono {A : Type} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    {p : Fin (m+1) → A} (hp : ∀ i, 0 ≤ p i) : Monotone (cuts p) :=
  fun _ _ hij => sum_le_sum_of_subset_of_nonneg
    (Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr hij)) (fun i _ _ => hp i)

theorem cuts_range (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (j : Fin m) :
    cuts p j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => hp i,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp i)).trans_eq hs⟩

/-- A cumulative probability differs by at most TV, without the
factor of two from bounding its terms separately. -/
theorem cuts_error (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (j : Fin m) :
    |cuts p j - cuts q j| ≤ tv p q := by
  let A := Iic j.castSucc
  let r := fun i => p i - q i
  have hz : ∑ i, r i = 0 := by simp only [r,sum_sub_distrib,hp,hq,sub_self]
  have hc : ∑ i ∈ Aᶜ, r i = -(∑ i ∈ A, r i) :=
    eq_neg_of_add_eq_zero_right ((sum_add_sum_compl A r).trans hz)
  rw [cuts,cuts,← sum_sub_distrib,tv,← sum_add_sum_compl A]
  have ha := abs_sum_le_sum_abs r A
  have hb := abs_sum_le_sum_abs r Aᶜ
  rw [hc,abs_neg] at hb
  change |∑ i ∈ A, r i| ≤ ((∑ i ∈ A, |r i|) + ∑ i ∈ Aᶜ, |r i|) / 2
  linarith

/-- Inverting the cumulative probabilities recovers every atom. -/
theorem cuts_law (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    law unitDraw (pick (cuts p)) = p := by
  let f := pick (cuts p)
  have hf : Fibers f := pick_fibers (cuts_mono hp)
  have he (j : Fin (m+1)) : ∑ i ∈ Iic j, law unitDraw f i = ∑ i ∈ Iic j, p i := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [show Iic (Fin.last m) = univ by ext i; simp [Fin.le_last],law_sum _ hf,hs]
    · have hu : (⋃ k ∈ Iic i.castSucc, {u | f u = k}) = {u | (f u).val ≤ i.val} := by
        ext u
        simp only [Set.mem_iUnion,Set.mem_setOf_eq,mem_Iic,Fin.le_def]
        exact ⟨fun ⟨k,hk,h⟩ => h.symm ▸ hk, fun h => ⟨f u,h,rfl⟩⟩
      have hd : (↑(Iic i.castSucc) : Set (Fin (m+1))).PairwiseDisjoint
          (fun k => {u | f u = k}) := by
        apply Set.pairwiseDisjoint_iff.mpr
        rintro k _ l _ ⟨u,hk,hl⟩
        exact (show f u = k from hk).symm.trans hl
      unfold law
      rw [← measureReal_biUnion_finset hd (fun k _ => hf k) (fun _ _ => measure_ne_top _ _),hu]
      exact pick_cumulative (cuts_mono hp) (cuts_range hp hs) i
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [show Iic (0 : Fin (m+1)) = {0} by ext; simp] using he 0
  · have hi : Iic i.succ = insert i.succ (Iic i.castSucc) := by
      ext k
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ]
      change k.val ≤ i.val+1 ↔ k.val = i.val+1 ∨ k.val ≤ i.val
      omega
    have hn : i.succ ∉ Iic i.castSucc := by simp
    have h := he i.succ
    rw [hi,sum_insert hn,sum_insert hn,he i.castSucc] at h
    exact add_right_cancel h

end Cumulative


/-- Keep, common zero, common one, extra zero, extra one. -/
def labelOrder : Fin 5 ≃ Label where
  toFun := ![none, some (true,false), some (true,true), some (false,false), some (false,true)]
  invFun
    | none => 0
    | some (true,false) => 1
    | some (true,true) => 2
    | some (false,false) => 3
    | some (false,true) => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv l := by
    rcases l with _|⟨x,y⟩
    · rfl
    cases x <;> cases y <;> rfl

/-- The finite decoder compares its word to these four cumulative
counts in the same order. No positive label mass is required. -/
theorem choose_integer (c : Label → ℕ) (a : ℕ) :
    labelOrder (pick (cuts (c ∘ labelOrder)) a) = choose c a := by
  let r := cuts (c ∘ labelOrder)
  have ht (j : Fin 4) := pick_le (F := r) (cuts_mono fun _ => Nat.zero_le _) a j
  have h0 : r 0 = c none := by
    rw [show r 0 = ∑ i ∈ ({0} : Finset (Fin 5)), (c ∘ labelOrder) i from
      congrArg (fun s => ∑ i ∈ s, (c ∘ labelOrder) i)
        (show Iic (0 : Fin 4).castSucc = {0} by decide),sum_singleton]
    rfl
  have hs (i : Fin 3) : r i.succ = r i.castSucc + c (labelOrder i.succ.castSucc) := by
    have he : Iic (i.succ.castSucc) = insert (i.succ.castSucc) (Iic i.castSucc.castSucc) := by
      ext k
      simp only [mem_insert,mem_Iic,Fin.le_def,Fin.ext_iff]
      change k.val ≤ i.val+1 ↔ k.val = i.val+1 ∨ k.val ≤ i.val
      omega
    have hn : i.succ.castSucc ∉ Iic i.castSucc.castSucc := by simp
    simp only [r,cuts,he,sum_insert hn,Function.comp_apply,add_comm]
  have h1 : r 1 = r 0 + c (some (true,false)) := hs 0
  have h2 : r 2 = r 1 + c (some (true,true)) := hs 1
  have h3 : r 3 = r 2 + c (some (false,false)) := hs 2
  change labelOrder (pick r a) = _
  unfold LabelWords.choose
  dsimp only
  rw [← h0,← h1,← h2,← h3]
  simp only [← ht]
  generalize pick r a = i
  fin_cases i <;> rfl

theorem choose_cell {b : ℕ} (c : Label → ℕ) {u : ℝ} {r : Fin (2^b)} (hu : u ∈ cell r) :
    labelOrder (pick (cuts (fun i => (c (labelOrder i) : ℝ)/2^b)) u) = choose c r.val := by
  have he : cuts (fun i => (c (labelOrder i) : ℝ)/2^b) =
      fractions b (cuts (c ∘ labelOrder)) := by
    funext j
    simp [cuts,fractions,← sum_div]
  rw [he,pick_cell _ hu,choose_integer]

end
end Paper.RouteBudget
