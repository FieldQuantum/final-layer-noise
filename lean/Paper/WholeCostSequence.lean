import Paper.WholeCostUnread
import Paper.SlidingCostDefs

/-!
# One reveal sequence in SM S4

The update counts unread blocks only after inserting the target and the
newly revealed bit. The statement holds for every fixed ordering of the
retained sites and allows arbitrary overlap between the witnessing families.
-/
set_option autoImplicit false
namespace Paper.WholeCost
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.CircuitDisintegration
open Paper.SlidingCost Paper.SingleSiteConcrete
noncomputable section

variable {L d : ℕ} {i : Site L} {B : Finset (Site L)} {xs : List (Site L)}

/-- A history-dependent summand, evaluated in the prescribed order. -/
def along (f : Finset (Site L) → Site L → ℝ) : Finset (Site L) → List (Site L) → ℝ
  | _, [] => 0
  | A, j :: js => f A j + along f (insert j A) js

def change (d : ℕ) (i : Site L) (A : Finset (Site L)) (j : Site L) : ℝ :=
  meanResidual L d A {j} i

def holeCost (d : ℕ) (i : Site L) (A : Finset (Site L)) (j : Site L) : ℝ :=
  exp (-(unreadCount d (insert i (insert j A)):ℝ))

theorem any_order (d : ℕ) (i : Site L) (hx : xs.Nodup) (hB : Disjoint B xs.toFinset) :
    meanResidual L d B xs.toFinset i ≤ along (change d i) B xs := by
  induction xs generalizing B with
  | nil => simp [along,meanResidual_empty]
  | cons j js ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp hx
    have hj : j ∉ js.toFinset := by simpa using hn
    rw [List.toFinset_cons,disjoint_insert_right] at hB
    have hu := meanResidual_union_le_add (d := d) i
      (disjoint_singleton_right.mpr hB.1) hB.2 (disjoint_singleton_left.mpr hj)
    simp only [← insert_empty_eq, insert_union, empty_union,union_insert,union_empty] at hu
    rw [List.toFinset_cons,along]
    exact hu.trans (add_le_add le_rfl (ih hx (disjoint_insert_left.mpr ⟨hj,hB.2⟩)))

theorem unread_order (hp : UnreadPair d) (hN : 1 ≤ N_of_Ld L d)
    (hi : i ∉ B) (hx : xs.Nodup) (hB : Disjoint B xs.toFinset) (hi' : i ∉ xs.toFinset) :
    along (change d i) B xs ≤
      16*exp 1*((N_of_Ld L d:ℝ)^2 *
        (∑ j ∈ xs.toFinset, exp (-(blockRadius d i j:ℝ))) + along (holeCost d i) B xs) := by
  induction xs generalizing B with
  | nil => simp [along]
  | cons j js ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp hx
    have hj : j ∉ js.toFinset := by simpa using hn
    rw [List.toFinset_cons,disjoint_insert_right] at hB
    rw [List.toFinset_cons,mem_insert,not_or] at hi'
    have ht := ih (show i ∉ insert j B by simp [hi'.1,hi]) hx
      (disjoint_insert_left.mpr ⟨hj,hB.2⟩) hi'.2
    have hs : change d i B j ≤
        16*exp 1*((N_of_Ld L d:ℝ)^2 * exp (-(blockRadius d i j:ℝ)) + holeCost d i B j) := by
      unfold change
      rw [meanResidual_singleton_eq_pairMean hi'.1 hi hB.1]
      exact hp L hN _ _ _
    rw [List.toFinset_cons,sum_insert hj,along,along]
    exact (add_le_add hs ht).trans_eq (by ring)

theorem unread_three {S : Finset (Site L)} {P Q R : Labels}
    (hP : Holes d S P Prod.fst) (hQ : Holes d S Q Prod.snd) (hR : Holes d S R Prod.fst) :
    exp (-(unreadCount d S:ℝ)) ≤ discount^(P.card+Q.card)*discount^R.card := by
  rw [discount_pow,discount_pow]
  simpa only [neg_mul,one_mul] using
    (BandAudit.row_column_discount (m := unreadCount d S) (show (0:ℝ) ≤ 1 by norm_num)
      (hP.le_projection.trans (le_max_left _ _))
      (hQ.le_projection.trans (le_max_right _ _))
      (hR.le_projection.trans (le_max_left _ _)))

theorem holeCost_order {P Q R : Labels} (hx : xs.Nodup)
    (hP : Holes d (insert i (B ∪ xs.toFinset)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ xs.toFinset)) Q Prod.snd)
    (hR : Holes d (insert i (B ∪ xs.toFinset)) R Prod.fst) :
    along (holeCost d i) B xs ≤
      (xs.toFinset.card:ℝ) * (discount^(P.card+Q.card)*discount^R.card) := by
  induction xs generalizing B with
  | nil => simp [along]
  | cons j js ih =>
    obtain ⟨hj,hx⟩ := List.nodup_cons.mp hx
    have hn : j ∉ js.toFinset := by simpa using hj
    rw [List.toFinset_cons,union_insert,← insert_union] at hP hQ hR
    have ht := ih hx hP hQ hR
    have hsub : insert i (insert j B) ⊆ insert i (insert j B ∪ js.toFinset) :=
      insert_subset_insert _ subset_union_left
    have hs := unread_three (hP.mono hsub) (hQ.mono hsub) (hR.mono hsub)
    rw [along, List.toFinset_cons, card_insert_of_not_mem hn, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul,add_comm]
    exact add_le_add ht hs

end
end Paper.WholeCost
