import Paper.WholeCostShell
import Paper.ColumnPair

/-!
# The exact unread-block count along a reveal sequence in SM S4

The larger of the number of occupied coordinate projections of the unread
blocks is attained by a family of witnesses. The row and column two-point
estimates use the same schedule.
-/
set_option autoImplicit false
namespace Paper.WholeCost
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.CircuitDisintegration
open scoped Classical
noncomputable section

variable {L d : ℕ}

/-- Entire blocks containing none of the measured sites in S. -/
def unread (d : ℕ) (S : Finset (Site L)) : Labels :=
  (grid (N_of_Ld L d)).filter fun p => ∀ x ∈ S, blockOf L d x ≠ p

def unreadCount (d : ℕ) (S : Finset (Site L)) : ℕ :=
  max ((unread d S).image Prod.fst).card ((unread d S).image Prod.snd).card

theorem unread_witness (d : ℕ) (S : Finset (Site L)) (c : Point → ℕ) :
    ∃ P, Holes d S P c ∧ P.card = ((unread d S).image c).card := by
  let U := (unread d S).image c
  have he : ∀ j ∈ U, ∃ p ∈ unread d S, c p = j := fun _ hj => mem_image.mp hj
  choose! f hf hc using he
  have hs : U.image f ⊆ unread d S := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hf j hj
  refine ⟨U.image f, ⟨hs.trans (filter_subset _ _),?_,?_⟩, card_image_of_injOn ?_⟩
  · intro x hx hm
    exact (mem_filter.mp (hs hm)).2 x hx rfl
  · intro a ha b hb hn h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    rw [hc j hj,hc k hk] at h
    exact hn (congrArg f h)
  · intro j hj k hk h
    exact (hc j hj).symm.trans ((congrArg c h).trans (hc k hk))

theorem Holes.le_projection {S : Finset (Site L)} {P : Labels} {c : Point → ℕ}
    (h : Holes d S P c) : P.card ≤ ((WholeCost.unread d S).image c).card := by
  have hsub : P ⊆ WholeCost.unread d S := by
    intro p hp
    exact mem_filter.mpr ⟨h.inside hp, fun x hx e => h.unread x hx (e.symm ▸ hp)⟩
  have hinj : Set.InjOn c P :=
    fun a ha b hb he => Classical.byContradiction fun hn => h.distinct a ha b hb hn he
  exact (card_image_of_injOn hinj).ge.trans (card_le_card (image_subset_image hsub))

theorem block_span (d : ℕ) (i j : Site L) :
    spanAtLeast (blockOf L d i) (blockOf L d j) (blockRadius d i j) := by
  unfold blockRadius
  rcases max_choice (natDist (blockOf L d i).1 (blockOf L d j).1)
      (natDist (blockOf L d i).2 (blockOf L d j).2) with h | h
  · rw [h]
    refine ⟨true,?_⟩
    simp only [coord,↓reduceIte,natDist]
    omega
  · rw [h]
    refine ⟨false,?_⟩
    simp only [coord,Bool.false_eq_true,↓reduceIte,natDist]
    omega

def UnreadPair (d : ℕ) : Prop :=
  ∀ L, 1 ≤ N_of_Ld L d → ∀ (S : Finset (Site L)) (a b : ↥S),
    pairMean (circuitFlipMeasure L d S) (fun u => marginalDist L d S u.1) Prod.snd a b ≤
      16*exp 1*((N_of_Ld L d:ℝ)^2 * exp (-(blockRadius d a.val b.val:ℝ)) +
        exp (-(unreadCount d S:ℝ)))

theorem unread_pair : ∃ d₀, 16 ≤ d₀ ∧ ∀ d ≥ d₀, UnreadPair d := by
  obtain ⟨d₁,hd₁,hrow⟩ := Paper.LocalEstimateConcrete.concrete_two_point_estimate
  obtain ⟨d₂,_,hcol⟩ := Paper.ColumnPair.concrete_two_point_estimate
  refine ⟨max d₁ d₂,hd₁.trans (le_max_left _ _),?_⟩
  intro d hd L hN S a b
  have hspan := block_span d a.val b.val
  unfold unreadCount
  rcases max_choice ((unread d S).image Prod.fst).card
      ((unread d S).image Prod.snd).card with h | h
  · obtain ⟨P,hp,he⟩ := unread_witness d S Prod.fst
    rw [h,← he]
    simpa only [neg_mul,one_mul] using
      (hrow d (by omega) L _ hN S a b P hp.inside
        (fun x => hp.unread x.val x.property) hp.distinct hspan).2
  · obtain ⟨P,hp,he⟩ := unread_witness d S Prod.snd
    rw [h,← he]
    simpa only [neg_mul,one_mul] using
      hcol d (by omega) L _ hN S a b P hp.inside
        (fun x => hp.unread x.val x.property) hp.distinct hspan

end
end Paper.WholeCost
