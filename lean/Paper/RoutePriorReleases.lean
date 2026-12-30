import Paper.RoutePriorPermanent

/-!
# S4. Individual releases of the reserved blocks

The actual new sites at a release are precisely the non-erased sites of
its reserved block. The other reserved blocks continue to contribute to
the lower bound for the unread count, including those entirely erased.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BlockOrder Paper.WholeCost
noncomputable section

variable {L d w k u : ℕ} {i : Site L} {E : Finset (Site L)} {R Q : Labels}
variable {A : Finset ℕ}

/-- A release can be empty even when its row was used in every previous
unread count. The difference of the two successive reveal sets describes
this directly, for an arbitrary order of the remaining rows. -/
theorem released_sites (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hu : u ∈ pastRows L d w k) (huA : u ∉ A) (E : Finset (Site L)) :
    let C := oldRegion L d w k \ E
    let X := C \ (insert u A).biUnion (reserve L d)
    let Y := C \ A.biUnion (reserve L d)
    Y \ X = reserve L d u \ E ∧ (Y \ X).card ≤ (side d)^2 ∧
      (Y \ X = ∅ ↔ reserve L d u ⊆ E) := by
  intro C X Y
  have hs : reserve L d u ⊆ oldRegion L d w k := past_block_subset hd hN hu 0
  have hdis : Disjoint (reserve L d u) (A.biUnion (reserve L d)) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨v,hv,hx'⟩ := mem_biUnion.mp h
    have he : u = v := congrArg Prod.fst ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
    exact huA (he.symm ▸ hv)
  have he : Y \ X = reserve L d u \ E := by
    ext x
    unfold X Y
    rw [biUnion_insert]
    constructor
    · intro h
      obtain ⟨hY,hX⟩ := mem_sdiff.mp h
      obtain ⟨hc,ha⟩ := mem_sdiff.mp hY
      have hn : x ∈ reserve L d u := by
        by_contra hno
        exact hX (mem_sdiff.mpr ⟨hc,fun hx => (mem_union.mp hx).elim hno ha⟩)
      exact mem_sdiff.mpr ⟨hn,(mem_sdiff.mp hc).2⟩
    · intro h
      obtain ⟨hx,hn⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hs hx,hn⟩,disjoint_left.mp hdis hx⟩,
        fun hX => (mem_sdiff.mp hX).2 (mem_union_left _ hx)⟩
  rw [he]
  exact ⟨rfl,(card_le_card sdiff_subset).trans (blockSites_card_le hd hN (u,0)),
    sdiff_eq_empty_iff_subset⟩

/-- At any intermediate set X, including the current site, use all
three witnesses simultaneously. Before the reserved blocks A consists
of all exterior rows. At a release it can be the q remaining rows. -/
theorem unread_maximum (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hE : E ⊆ oldRegion L d w (blockOf L d i).1)
    (hr : R ⊆ grid (N_of_Ld L d))
    (hdist : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.1 ≠ b.1)
    (hrw : ∀ p ∈ R, blockSites L d p ⊆ E ∨ (blockOf L d i).1 < p.1)
    (hq : Q ⊆ grid (N_of_Ld L d))
    (hcw : ∀ p ∈ Q, p.1 = (blockOf L d i).1 ∧ (blockOf L d i).2 < p.2)
    (hA : A ⊆ outsideRows L d w (blockOf L d i).1)
    (X : Finset (Site L)) (hX : X ⊆ oldRegion L d w (blockOf L d i).1 \ E)
    (hdis : Disjoint (A.biUnion (reserve L d)) X) (T : Finset (Site L)) :
    let m := unreadCount d (insert i (blockWindow T d w i ∪ X))
    let v := max A.card (max R.card Q.card)
    v ≤ m ∧ ((A.card:ℝ)+R.card+Q.card)/3 ≤ v := by
  intro m v
  obtain ⟨Z,hZ,hz⟩ := reserve_holes hd hN (blockWindow_strip hd hN T w i) hA hdis
  have hm : A.card ≤ m := hZ ▸ hz.le_projection.trans (le_max_left _ _)
  have hp : max R.card Q.card ≤ m := permanent_count hd hN hE hr hdist hrw hq hcw
    (insert_subset_insert i (union_subset_union Subset.rfl hX))
  refine ⟨max_le hm hp,?_⟩
  have h₁ : (A.card:ℝ) ≤ v := Nat.cast_le.mpr (le_max_left _ _)
  have h₂ : (R.card:ℝ) ≤ v := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : (Q.card:ℝ) ≤ v := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  linarith only [h₁,h₂,h₃]

end
end Paper.RoutePrior
