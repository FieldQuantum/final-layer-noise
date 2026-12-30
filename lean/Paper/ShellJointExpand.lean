import Paper.ShellJointDefs

/-!
# Finite expansions for a signed determinant

The functional below is subadditive for a disjoint union of tests and for a
difference of tests. The latter property, including its intersection term,
is needed when designating at least one inactive neighbor. It does not assume
monotonicity of the determinant under inclusion.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset
noncomputable section

variable {ξ α β : Type*} {C : (ξ → Prop) → ℝ} {K : ℝ}

structure Signed (C : (ξ → Prop) → ℝ) : Prop where
  zero : C (fun _ => False) = 0
  add : ∀ P Q : ξ → Prop, (∀ x, P x → Q x → False) →
    C (fun x => P x ∨ Q x) ≤ C P + C Q
  sub : ∀ P Q : ξ → Prop,
    C (fun x => P x ∧ ¬ Q x) ≤ C P + C (fun x => P x ∧ Q x)

theorem Signed.union (h : Signed C) (P Q : ξ → Prop) :
    C (fun x => P x ∨ Q x) ≤ C P + C Q + C (fun x => P x ∧ Q x) := by
  have he : (fun x => P x ∨ Q x) = (fun x => P x ∨ Q x ∧ ¬P x) := by
    funext x
    exact propext (by tauto)
  rw [he, add_assoc, show (fun x => P x ∧ Q x) = (fun x => Q x ∧ P x) from
    funext fun _ => propext and_comm]
  exact (h.add P (fun x => Q x ∧ ¬ P x) (fun _ hp hq => hq.2 hp)).trans
    (add_le_add le_rfl (h.sub Q P))

/-- Signed inclusion-exclusion, with the exact nonempty-subset term count. -/
theorem Signed.exists_bound (h : Signed C) (S : Finset α) (G : ξ → Prop) (p : α → ξ → Prop)
    (hb : ∀ T ⊆ S, T.Nonempty → C (fun x => G x ∧ ∀ j ∈ T, p j x) ≤ K) :
    C (fun x => G x ∧ ∃ j ∈ S, p j x) ≤ (2^S.card - 1) * K := by
  classical
  induction S using Finset.induction_on generalizing G with
  | empty => simp [h.zero]
  | @insert a S ha ih =>
    let P := fun x => G x ∧ p a x
    let Q := fun x => G x ∧ ∃ j ∈ S, p j x
    have he : (fun x => G x ∧ ∃ j ∈ insert a S, p j x) = (fun x => P x ∨ Q x) := by
      funext x
      simp only [P, Q, exists_mem_insert, and_or_left]
    have hp : C P ≤ K := by
      simpa [P] using hb {a} (singleton_subset_iff.mpr (mem_insert_self _ _)) (singleton_nonempty _)
    have hq : C Q ≤ (2^S.card-1)*K :=
      ih G (fun T hT => hb T (hT.trans (subset_insert _ _)))
    have hpq : C (fun x => P x ∧ Q x) ≤ (2^S.card-1)*K := by
      have hsame : (fun x => P x ∧ Q x) = (fun x => P x ∧ ∃ j ∈ S, p j x) := by
        funext x
        unfold P Q
        exact propext (by tauto)
      rw [hsame]
      apply ih P
      intro T hT _
      simpa only [P, forall_mem_insert, and_assoc] using
        hb (insert a T) (insert_subset_insert a hT) (insert_nonempty _ _)
    rw [he, card_insert_of_not_mem ha]
    exact (h.union P Q).trans ((add_le_add (add_le_add hp hq) hpq).trans_eq (by ring))

/-- A disjoint alternative needs exactly one term per choice. -/
theorem Signed.disjoint_choices (h : Signed C) (S : Finset β) (G : ξ → Prop) (p : β → ξ → Prop)
    (hu : ∀ a ∈ S, ∀ b ∈ S, ∀ x, p a x → p b x → a = b)
    (hb : ∀ a ∈ S, C (fun x => G x ∧ p a x) ≤ K) :
    C (fun x => G x ∧ ∃ a ∈ S, p a x) ≤ (S.card:ℝ)*K := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a S ha ih =>
    let P := fun x => G x ∧ p a x
    let Q := fun x => G x ∧ ∃ j ∈ S, p j x
    have he : (fun x => G x ∧ ∃ j ∈ insert a S, p j x) = (fun x => P x ∨ Q x) := by
      funext x
      simp only [P, Q, exists_mem_insert, and_or_left]
    have hd : ∀ x, P x → Q x → False := by
      rintro x ⟨_,ha'⟩ ⟨_,b,hb',hbx⟩
      have hab := hu a (mem_insert_self _ _) b (mem_insert_of_mem hb') x ha' hbx
      exact ha (hab.symm ▸ hb')
    have hq : C Q ≤ (S.card:ℝ)*K := ih
      (fun a' ha' b hb' => hu a' (mem_insert_of_mem ha') b (mem_insert_of_mem hb'))
      (fun a' ha' => hb a' (mem_insert_of_mem ha'))
    rw [he, card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one]
    exact (h.add P Q hd).trans
      ((add_le_add (hb a (mem_insert_self _ _)) hq).trans_eq (by ring))

/-- Assign one of a finite set of mutually exclusive choices at every index.
This is used first for the first missed shell and again for assigning each
selected hit to one of the two copies. -/
theorem Signed.assign [Nonempty β] (h : Signed C) (J : Finset α) (T : Finset β)
    (G : ξ → Prop) (p : α → β → ξ → Prop)
    (hu : ∀ j ∈ J, ∀ a ∈ T, ∀ b ∈ T, ∀ x, p j a x → p j b x → a = b)
    (hb : ∀ f : α → β, (∀ j ∈ J, f j ∈ T) →
      C (fun x => G x ∧ ∀ j ∈ J, p j (f j) x) ≤ K) :
    C (fun x => G x ∧ ∀ j ∈ J, ∃ a ∈ T, p j a x) ≤ (T.card:ℝ)^J.card*K := by
  classical
  induction J using Finset.induction_on generalizing G with
  | empty =>
    simpa using hb (fun _ => Classical.choice (inferInstance : Nonempty β)) (by simp)
  | @insert j J hj ih =>
    let P := fun x => G x ∧ ∀ k ∈ J, ∃ a ∈ T, p k a x
    have he : (fun x => G x ∧ ∀ k ∈ insert j J, ∃ a ∈ T, p k a x) =
        (fun x => P x ∧ ∃ a ∈ T, p j a x) := by
      funext x
      simp only [P, forall_mem_insert]
      exact propext (by tauto)
    rw [he, card_insert_of_not_mem hj, pow_succ', mul_assoc]
    apply h.disjoint_choices T P (p j) (hu j (mem_insert_self _ _))
    intro a ha
    have he' : (fun x => P x ∧ p j a x) =
        (fun x => (G x ∧ p j a x) ∧ ∀ k ∈ J, ∃ b ∈ T, p k b x) := by
      funext x
      unfold P
      exact propext (by tauto)
    rw [he']
    apply ih _ (fun k hk => hu k (mem_insert_of_mem hk))
    intro f hf
    let g := Function.update f j a
    have hg (k) (hk : k ∈ J) : g k = f k :=
      Function.update_of_ne (show k ≠ j by rintro rfl; exact hj hk) _ _
    have hgj : g j = a := Function.update_self _ _ _
    have hgT : ∀ k ∈ insert j J, g k ∈ T := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · rw [hgj]; exact ha
      · rw [hg k hk]; exact hf k hk
    refine le_trans (le_of_eq ?_) (hb g hgT)
    congr 1
    funext x
    simp only [forall_mem_insert, hgj, and_assoc]
    exact propext (and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun k => forall_congr' fun hk => by rw [hg k hk])

end
end Paper.ShellJoint
