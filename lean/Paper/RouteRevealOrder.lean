import Paper.RouteRevealDistance
import Paper.GroupCostSharpSeries
import Paper.ReviewTensorlocalReserve

/-!
# One physical reveal order on an arbitrary group grid

Both endpoints are removed from the unread groups before a reveal is
charged. The two-point input is the same one for every conditioning set
in the sequence. The schedule is a parameter of the physical Born law.
-/
set_option autoImplicit false
namespace Paper.RouteReveal
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.GroupCost
open Paper.WholeCost (along)
noncomputable section

variable {L N D d : ℕ} {σ : ℕ → Fin 4} {β : ℝ} {G : Partition L N D}
  {S B : Finset (Site L)} {xs : List (Site L)} {i : Site L}

/-- Groups disjoint from all sites currently included in the marginal. -/
def unread (G : Partition L N D) (S : Finset (Site L)) : Labels :=
  grid N \ S.image (blockOf G)

def unreadCount (G : Partition L N D) (S : Finset (Site L)) : ℕ :=
  max ((unread G S).image Prod.fst).card ((unread G S).image Prod.snd).card

theorem projection_le {P : Labels} {c : Point → ℕ} (h : Holes G S P c) :
    P.card ≤ ((unread G S).image c).card := by
  have hs : P ⊆ unread G S := by
    intro p hp
    refine mem_sdiff.mpr ⟨h.inside hp,?_⟩
    intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact h.unread x hx hp
  have hinj : Set.InjOn c P := fun a ha b hb he =>
    Classical.byContradiction fun hn => h.distinct a ha b hb hn he
  exact (card_image_of_injOn hinj).ge.trans (card_le_card (image_subset_image hs))

/-- Representatives of one projection of the entire unread set realize
its cardinality, so the larger count can be used in the pair estimate. -/
theorem witness (G : Partition L N D) (S : Finset (Site L)) (c : Point → ℕ) :
    ∃ P, Holes G S P c ∧ P.card = ((unread G S).image c).card := by
  let U := (unread G S).image c
  have he : ∀ j ∈ U, ∃ p ∈ unread G S, c p = j := fun _ hj => mem_image.mp hj
  choose! f hf hc using he
  have hs : U.image f ⊆ unread G S := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hf j hj
  refine ⟨U.image f,⟨hs.trans sdiff_subset,?_,?_⟩,card_image_of_injOn ?_⟩
  · exact fun x hx hm => (mem_sdiff.mp (hs hm)).2 (mem_image_of_mem _ hx)
  · intro a ha b hb hn h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    rw [hc j hj,hc k hk] at h
    exact hn (congrArg f h)
  · intro j hj k hk h
    exact (hc j hj).symm.trans ((congrArg c h).trans (hc k hk))

theorem pair (hp : SharpPairEstimate σ G d β) (S : Finset (Site L)) (a b : ↥S) :
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd a b ≤
    144*exp 1*((N:ℝ)^2 * exp (-(separation G a.val b.val:ℝ)) +
      exp (-β * (unreadCount G S:ℝ))) := by
  have h := hp S a b _ (span G a.val b.val)
  unfold unreadCount
  rcases max_choice ((unread G S).image Prod.fst).card
      ((unread G S).image Prod.snd).card with hm|hm
  · obtain ⟨P,hP,hc⟩ := witness G S Prod.fst
    rw [hm,← hc]
    exact h P hP.inside hP.unread _ (Or.inl rfl) hP.distinct
  · obtain ⟨Q,hQ,hc⟩ := witness G S Prod.snd
    rw [hm,← hc]
    exact h Q hQ.inside hQ.unread _ (Or.inr rfl) hQ.distinct

def charge (G : Partition L N D) (β : ℝ) (i : Site L) (A : Finset (Site L)) (j : Site L) :=
  exp (-β * (unreadCount G (insert i (insert j A)):ℝ))

/-- The two sums of SM 1626–1629 for any fixed order with no repeated site.
The first is independent of the order. The second uses the actual prefix. -/
theorem any_order (hp : SharpPairEstimate σ G d β) (hi : i ∉ B)
    (hx : xs.Nodup) (hB : Disjoint B xs.toFinset) (hi' : i ∉ xs.toFinset) :
    meanResidual σ L d B xs.toFinset i ≤
      144*exp 1*((N:ℝ)^2 * (∑ j ∈ xs.toFinset, exp (-(separation G i j:ℝ))) +
        along (charge G β i) B xs) := by
  induction xs generalizing B with
  | nil => simp [along,meanResidual_empty]
  | cons j js ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp hx
    have hj : j ∉ js.toFinset := by simpa using hn
    rw [List.toFinset_cons,disjoint_insert_right] at hB
    rw [List.toFinset_cons,mem_insert,not_or] at hi'
    have ht := ih (show i ∉ insert j B by simp [hi'.1,hi]) hx
      (disjoint_insert_left.mpr ⟨hj,hB.2⟩) hi'.2
    have hu := meanResidual_union_le_add (σ := σ) (d := d) i
      (disjoint_singleton_right.mpr hB.1) hB.2 (disjoint_singleton_left.mpr hj)
    simp only [← insert_empty_eq,insert_union,empty_union,union_insert,union_empty] at hu
    have hs : meanResidual σ L d B {j} i ≤
        144*exp 1*((N:ℝ)^2 * exp (-(separation G i j:ℝ)) + charge G β i B j) := by
      rw [meanResidual_singleton_eq_pairMean hi'.1 hi hB.1]
      exact pair hp _ _ _
    rw [List.toFinset_cons,sum_insert hj,along]
    exact hu.trans ((add_le_add hs ht).trans_eq (by ring))

/-- Use the full maximum even when an unread group is counted twice. -/
theorem maximum_count {P Q R : Labels}
    (hP : Holes G S P Prod.fst) (hQ : Holes G S Q Prod.snd) (hR : Holes G S R Prod.fst) :
    max R.card (max P.card Q.card) ≤ unreadCount G S :=
  max_le ((projection_le hR).trans (le_max_left _ _))
    (max_le_max (projection_le hP) (projection_le hQ))

/-- Uniform bound within a segment of the list, using witnesses still
unread at its end. A group being entered cannot be used for this charge. -/
theorem segment {P Q R : Labels} (hb : 0 ≤ β) (hx : xs.Nodup)
    (hP : Holes G (insert i (B ∪ xs.toFinset)) P Prod.fst)
    (hQ : Holes G (insert i (B ∪ xs.toFinset)) Q Prod.snd)
    (hR : Holes G (insert i (B ∪ xs.toFinset)) R Prod.fst) :
    along (charge G β i) B xs ≤
      (xs.toFinset.card:ℝ) * (sharpDiscount β^(P.card+Q.card)*sharpDiscount β^R.card) := by
  induction xs generalizing B with
  | nil => simp [along]
  | cons j js ih =>
    obtain ⟨hj,hx⟩ := List.nodup_cons.mp hx
    have hn : j ∉ js.toFinset := by simpa using hj
    rw [List.toFinset_cons,union_insert,← insert_union] at hP hQ hR
    have ht := ih hx hP hQ hR
    have hsub : insert i (insert j B) ⊆ insert i (insert j B ∪ js.toFinset) :=
      insert_subset_insert _ subset_union_left
    have hm := maximum_count (hP.mono hsub) (hQ.mono hsub) (hR.mono hsub)
    rw [along,List.toFinset_cons,card_insert_of_not_mem hn,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    refine add_le_add ht ?_
    rw [sharpDiscount_pow,sharpDiscount_pow]
    exact BandAudit.row_column_discount hb
      ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hm)) ((le_max_left _ _).trans hm)

end
end Paper.RouteReveal
