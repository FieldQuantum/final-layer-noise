import Paper.WholeCostDefs

/-!
# Reserving a block in every complete outside row

The first group contains the sites in none of the reserves. Releasing one
reserve at a time afterwards incurs a geometric sum. Reservations that lie
entirely in the deleted set, including those in future rows, add no sites.
The distance cost is charged only once per site.
-/

set_option autoImplicit false

namespace Paper.WholeCost

open Finset

noncomputable section

private theorem release_bound {a b r M K x y z : ℝ} {q : ℕ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hr1 : r < 1)
    (hcount : z + x = y) (hsize : z ≤ M) :
    x*a + b * (K + M/(1-r)*r^(q+1)) + z*(a + b*r^q) ≤
      y*a + b * (K + M/(1-r)*r^q) := by
  have hcoef : M/(1-r)*(1-r) = M := div_mul_cancel₀ _ (sub_pos.mpr hr1).ne'
  calc
    _ = y*a + b * (K + M/(1-r)*r^(q+1)) + z*(b*r^q) := by rw [← hcount]; ring
    _ ≤ y*a + b * (K + M/(1-r)*r^(q+1)) + M*(b*r^q) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hsize (by positivity))
    _ = y*a + b * (K + M/(1-r)*r^q) := by
      rw [pow_succ]
      linear_combination -b * r^q * hcoef

/-- Sum a per-batch cost when revealing a subset of the target region.
Here `R` always indexes reserves which are still completely unread at the end
of the batch. This rules out counting the block currently being entered.
No covering assumption or nonemptiness assumption on the reserves is needed. -/
theorem reserve_telescope {ι V : Type} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (res : ι → Finset V) (C : Finset V) (F : Finset V → ℝ)
    {a b r M : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hr1 : r < 1) (hM : 0 ≤ M)
    (hsize : ∀ j ∈ S, ((res j).card : ℝ) ≤ M)
    (hzero : F ∅ = 0)
    (hstep : ∀ R ⊆ S, ∀ X Y : Finset V, X ⊆ Y → Y ⊆ C → Disjoint (R.biUnion res) Y →
      F Y ≤ F X + ((Y \ X).card : ℝ) * (a + b * r ^ R.card)) :
    F C ≤ (C.card : ℝ) * a + b * ((C.card : ℝ) * r ^ S.card + M/(1-r)) := by
  let seen (R : Finset ι) := C \ R.biUnion res
  have walk (A : Finset ι) (hA : A ⊆ S) :
      F (seen (S \ A)) ≤ ((seen (S \ A)).card : ℝ) * a +
        b * ((C.card : ℝ) * r ^ S.card + M/(1-r) * r^(S \ A).card) := by
    induction A using Finset.induction_on with
    | empty =>
      rw [sdiff_empty]
      have hfirst := hstep S Subset.rfl ∅ (seen S) (empty_subset _) sdiff_subset
        Finset.disjoint_sdiff
      rw [hzero, zero_add, sdiff_empty] at hfirst
      refine hfirst.trans ?_
      rw [mul_add]
      apply add_le_add le_rfl
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hb
      have hleft : ((seen S).card : ℝ) ≤ C.card := by
        exact_mod_cast card_le_card (show seen S ⊆ C from sdiff_subset)
      have hpos := sub_pos.mpr hr1
      exact (mul_le_mul_of_nonneg_right hleft (pow_nonneg hr _)).trans
        (le_add_of_nonneg_right (by positivity))
    | @insert j A hj ih =>
      have hjS := hA (mem_insert_self j A)
      let R := S \ insert j A
      have hjR : j ∉ R := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have hset : S \ A = insert j R := by
        ext k
        by_cases hk : k = j
        · subst k
          simp [hjS, hj]
        · simp [R, hk]
      have hprev := ih ((subset_insert j A).trans hA)
      rw [hset, card_insert_of_not_mem hjR] at hprev
      have hsub : seen (insert j R) ⊆ seen R := by
        unfold seen
        rw [biUnion_insert]
        exact sdiff_subset_sdiff Subset.rfl subset_union_right
      have hnew : seen R \ seen (insert j R) ⊆ res j := by
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
        obtain ⟨hxC, hxR⟩ := mem_sdiff.mp hx₁
        refine Classical.byContradiction fun hn => hx₂ ?_
        unfold seen
        rw [biUnion_insert]
        exact mem_sdiff.mpr ⟨hxC, fun h => (mem_union.mp h).elim hn hxR⟩
      have hcount : ((seen R \ seen (insert j R)).card : ℝ) +
          (seen (insert j R)).card = (seen R).card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have hbound : ((seen R \ seen (insert j R)).card : ℝ) ≤ M :=
        (Nat.cast_le.mpr (card_le_card hnew)).trans (hsize j hjS)
      have hlast := hstep R sdiff_subset _ _ hsub sdiff_subset Finset.disjoint_sdiff
      exact hlast.trans ((add_le_add hprev le_rfl).trans
        (release_bound hb hr hr1 hcount hbound))
  simpa [seen] using walk S Subset.rfl

end
end Paper.WholeCost
