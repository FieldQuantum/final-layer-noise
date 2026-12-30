import Paper.ReviewWholeFamilies
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # SM S3, the finite exchanges in the Boolean expansion -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer
noncomputable section

variable {X : Type*} [DecidableEq X] {W C : Finset X}

/-- The subset difference ranges over the entire complementary powerset. -/
theorem reorder (S : Finset X) (J : Finset X → ℝ) :
    (∑ W ∈ S.powerset, mob J W) =
      ∑ A ∈ S.powerset, J A * ∑ D ∈ (S \ A).powerset, (-1:ℝ)^D.card := by
  let F := fun A : Finset X => S.powerset.filter (A ⊆ ·)
  have he (W A : Finset X) :
      W ∈ S.powerset ∧ A ∈ W.powerset ↔ W ∈ F A ∧ A ∈ S.powerset := by
    simp only [F,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h,h.2.trans h.1⟩,fun h => h.1⟩
  unfold mob
  rw [sum_comm' he]
  refine sum_congr rfl fun A hA => ?_
  rw [mul_sum]
  refine sum_bij' (fun W _ => W \ A) (fun D _ => D ∪ A) ?_ ?_ ?_ ?_ ?_
  · intro W hw
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hw).1)
      (Subset.refl A))
  · intro D hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      ((mem_powerset.mp hd).trans sdiff_subset) (mem_powerset.mp hA)),subset_union_right⟩
  · intro W hw
    exact sdiff_union_of_subset (mem_filter.mp hw).2
  · intro D hd
    exact union_sdiff_cancel_right (disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (mem_powerset.mp hd h)).2 h')
  · intro W hw
    rw [card_sdiff (mem_filter.mp hw).2,mul_comm]

theorem toggle (h : C.Nonempty) :
    (∑ D ∈ C.powerset, (-1:ℝ)^D.card) = 0 := by
  obtain ⟨x,hx⟩ := h
  rw [← insert_erase hx,sum_powerset_insert (not_mem_erase _ _),← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have he : x ∉ S := fun a => not_mem_erase x C (mem_powerset.mp hS a)
  rw [card_insert_of_not_mem he,pow_succ]
  ring

theorem reindexed_recovery (S : Finset X) (J : Finset X → ℝ) :
    (∑ A ∈ S.powerset, J A * ∑ D ∈ (S \ A).powerset, (-1:ℝ)^D.card) = J S := by
  rw [sum_eq_single S]
  · simp
  · intro A ha hn
    have h := sdiff_nonempty.mpr (show ¬ S ⊆ A from
      fun h => hn (Subset.antisymm (mem_powerset.mp ha) h))
    rw [toggle h,mul_zero]
  · exact fun h => (h (mem_powerset.mpr (Subset.refl S))).elim

/-- The printed product decomposition for deleting a component is valid
for any set C on which the entire truth table is insensitive. -/
theorem deletion_factor (hc : C ⊆ W) (J : Finset X → ℝ)
    (h : ∀ A ⊆ W, J (A \ C) = J A) :
    mob J W = ∑ B ∈ (W \ C).powerset, (-1:ℝ)^((W \ C).card-B.card) * J B *
      ∑ D ∈ C.powerset, (-1:ℝ)^(C.card-D.card) := by
  unfold mob
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun A _ => (A \ C,A ∩ C)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp ha)
      (Subset.refl C)),mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp ha).trans sdiff_subset)
      ((mem_powerset.mp hb).trans hc))
  · intro A _
    exact sdiff_union_inter A C
  · rintro ⟨B,D⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have hB := mem_powerset.mp ha
    have hD := mem_powerset.mp hb
    apply Prod.ext <;> ext x <;> simp only [mem_sdiff,mem_inter,mem_union]
    · exact ⟨fun h => h.1.resolve_right (fun hd => h.2 (hD hd)),
        fun hx => ⟨Or.inl hx,(mem_sdiff.mp (hB hx)).2⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun hx => (mem_sdiff.mp (hB hx)).2 h.2),
        fun hx => ⟨Or.inr hx,hD hx⟩⟩
  · intro A ha
    have ha' := mem_powerset.mp ha
    have hn := card_le_card hc
    have hA := card_le_card ha'
    have hB := card_le_card (sdiff_subset_sdiff ha' (Subset.refl C))
    have hD := card_le_card (show A ∩ C ⊆ C from inter_subset_right)
    have hcard := card_sdiff_add_card_inter A C
    have he : W.card - A.card = ((W \ C).card - (A \ C).card) + (C.card - (A ∩ C).card) := by
      rw [card_sdiff hc] at hB ⊢
      omega
    dsimp only
    rw [he,pow_add,h A ha']
    ring

theorem positive_orders (x : ℝ) :
    HasSum (fun n : ℕ => x^(n+1) / (Nat.factorial (n+1):ℝ)) (exp x - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ℝ x
  rw [←Real.exp_eq_exp_ℝ] at h
  simpa using (hasSum_nat_add_iff' 1).mpr h

end
end Paper.ReviewWhole
