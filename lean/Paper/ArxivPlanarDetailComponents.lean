import Paper.ReviewWholeMobius

/-!
# SM S3, lines 1363–1370, 1409 and 1422–1425. Deleting a whole component

The cancellation criterion tests every subset of W. The two applications
below establish that criterion for the long and the near events before
applying the finite Möbius cancellation lemma.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset FinalLayer
open Paper.ReviewWhole (components component_prop allNear near near_mono deletion_factor)
open scoped Classical
noncomputable section

variable {W C P : Labels} {R : ℕ}

/-- The complementary cardinality in the inner sum of the displayed
deletion factor gives exactly the product of |C| copies of 1 - 1. -/
theorem deletion_sum (hc : C ⊆ W) (hne : C.Nonempty) (J : Labels → ℝ)
    (h : ∀ A ⊆ W, J (A \ C) = J A) :
    let S := ∑ D ∈ C.powerset, (-1:ℝ)^(C.card - D.card)
    S = (1-1:ℝ)^C.card ∧ S = 0 ∧ mob J W = 0 := by
  intro S
  have he : S = (1-1:ℝ)^C.card := by
    rw [sub_eq_add_neg,← prod_const,Finset.prod_add]
    refine sum_congr rfl fun D hD => ?_
    rw [prod_const,prod_const,one_pow,one_mul,card_sdiff (mem_powerset.mp hD)]
  have hz : S = 0 := he.trans (by rw [sub_self,zero_pow (card_pos.mpr hne).ne'])
  refine ⟨he,hz,?_⟩
  rw [deletion_factor hc J h]
  exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ hz

/-- A connected witness in a subset of W that intersects a component
of W has to lie entirely in that component. -/
theorem delete_component (hc : C ∈ components W) (J : Labels → Prop)
    (h : ∀ B ⊆ C, ¬ J B) (A : Labels) (ha : A ⊆ W) :
    hasGroup J (A \ C) ↔ hasGroup J A := by
  constructor
  · rintro ⟨B,hb,hi,hj⟩
    exact ⟨B,hb.trans sdiff_subset,hi,hj⟩
  rintro ⟨B,hb,hi,hj⟩
  refine ⟨B,?_,hi,hj⟩
  intro x hx
  refine mem_sdiff.mpr ⟨hb hx,fun hxc => ?_⟩
  apply h B _ hj
  obtain ⟨v,_,rfl⟩ := mem_image.mp hc
  exact fun y hy => (island_closed hi (hb.trans ha) hx hy).mp hxc

theorem delete_short (hc : C ∈ components W) (hr : C.card < R) :
    (∀ A ⊆ W, largeEvent R (A \ C) ↔ largeEvent R A) ∧ mob (truth (largeEvent R)) W = 0 := by
  have he : ∀ A ⊆ W, largeEvent R (A \ C) ↔ largeEvent R A :=
    delete_component hc _ (fun _ h => not_le.mpr (lt_of_le_of_lt (card_le_card h) hr))
  refine ⟨he,(deletion_sum (component_prop hc).1 (component_prop hc).2.1 _ ?_).2.2⟩
  intro A ha
  simp only [truth,he A ha]

theorem delete_uncovered (hc : C ∈ components W) (hp : ∀ p ∈ P, ¬ near p C) :
    (∀ A ⊆ W, allNear P (A \ C) ↔ allNear P A) ∧ mob (truth (allNear P)) W = 0 := by
  have he : ∀ A ⊆ W, allNear P (A \ C) ↔ allNear P A := by
    intro A ha
    unfold allNear
    exact forall_congr' fun p => forall_congr' fun h =>
      delete_component hc (near p) (fun _ hb hn => hp p h (near_mono hb hn)) A ha
  refine ⟨he,(deletion_sum (component_prop hc).1 (component_prop hc).2.1 _ ?_).2.2⟩
  intro A ha
  simp only [truth,he A ha]

/-- The two-variable example in the text. Deleting u leaves the value
on W unchanged even though the coefficient at W is exactly -1. -/
theorem two_bit_test {u v : Point} (h : u ≠ v) :
    let J := truth (fun A => u ∈ A ∨ v ∈ A)
    let W : Labels := {u,v}
    (∀ A, J A = mark {u} A + mark {v} A - mark {u} A * mark {v} A) ∧
      J (W \ {u}) = J W ∧ J ({u} \ {u}) ≠ J {u} ∧ mob J W = -1 := by
  intro J W
  refine ⟨?_,?_,?_,?_⟩
  · intro A
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [J,truth,mark,hu,hv]
  · simp [J,W,truth,h.symm]
  · simp [J,truth]
  · have hs (f : Labels → ℝ) : mob f {v} = f {v} - f ∅ := by
      rw [← insert_empty_eq v,mob_insert f (by simp)]
      simp [mob]
    unfold W
    rw [mob_insert J (by simp [h]),hs,hs]
    norm_num [J,truth,h,h.symm]

end
end Paper.ArxivPlanar
