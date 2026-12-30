import Paper.ReviewWholeCases

/-! # SM S3, support of the inclusion-exclusion coefficients -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset FinalLayer
open Paper.CoarseGrid (natDist)
open Paper.CycleCircuit (blockGap separate)
open scoped Classical
noncomputable section

variable {x p : Point} {D W C P : Finset Point}

theorem deletion {X : Type*} [DecidableEq X] {C W : Finset X} (hc : C ⊆ W)
    (hne : C.Nonempty) (J : Finset X → ℝ) (h : ∀ A ⊆ W, J (A \ C) = J A) :
    mob J W = 0 := by
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  obtain ⟨A,ha,he⟩ := mob_change (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl W),hn⟩ : W ∈ family W J) (hc hx)
  have ha' := ha.trans (erase_subset _ _)
  have h' : insert x A \ C = A \ C := by
    ext y
    by_cases heq : y = x
    · simp [heq,hx]
    · simp [heq]
  exact he ((h _ (insert_subset (hc hx) ha')).symm.trans (h' ▸ h A ha'))

def components (W : Finset Point) := W.image (piece touch W)

theorem component_prop (hc : C ∈ components W) :
    C ⊆ W ∧ island touch C := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  exact ⟨piece_subset,piece_island _ hx⟩

theorem piece_eq {a b : Point} (_ha : a ∈ W) (hb : b ∈ piece touch W a) :
    piece touch W a = piece touch W b := by
  ext x
  have h := (piece_mem.mp hb).2
  simp only [piece_mem,linked]
  exact and_congr_right fun _ =>
    ⟨fun k f hf => (h f hf).symm.trans (k f hf),fun k f hf => (h f hf).trans (k f hf)⟩

theorem components_sum (W : Finset Point) :
    ∑ C ∈ components W, C.card = W.card := by
  have hu : (components W).biUnion id = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨C,hc,hx⟩ := mem_biUnion.mp hx
      exact (component_prop hc).1 hx
    · intro hx
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem (piece touch W) hx,piece_self hx⟩
  have hd : (↑(components W) : Set (Finset Point)).PairwiseDisjoint id := by
    intro A hA B hB hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr (fun z h₁ h₂ => hn ((piece_eq hx h₁).trans (piece_eq hy h₂).symm))
  exact (card_biUnion hd).symm.trans (congrArg card hu)

theorem near_mono {V : Finset Point} (h : C ⊆ V) (hc : near p C) : near p V := by
  obtain ⟨x,hx,hx'⟩ := hc
  exact ⟨x,h hx,hx'.trans (card_le_card h)⟩

theorem component_iff :
    hasGroup (near p) W ↔ ∃ C ∈ components W, near p C := by
  constructor
  · rintro ⟨A,ha,hi,hp⟩
    obtain ⟨x,hx⟩ := hi.1
    refine ⟨_,mem_image_of_mem (piece touch W) (ha hx),near_mono ?_ hp⟩
    exact fun y hy => (island_closed hi ha hx hy).mp (piece_self (ha hx))
  · rintro ⟨C,hc,h⟩
    exact ⟨C,(component_prop hc).1,(component_prop hc).2,h⟩

theorem near_support (hw : W ∈ family D (truth (allNear P))) :
    allNear P W ∧ blanket touch W (fun C => ∃ p ∈ P, near p C) := by
  have hm : ∀ A B, A ⊆ B → allNear P A → allNear P B := by
    intro A B ha h p hp
    obtain ⟨C,hc,hi,he⟩ := h p hp
    exact ⟨C,hc.trans ha,hi,he⟩
  constructor
  · by_contra hn
    apply (mem_filter.mp hw).2
    apply sum_eq_zero
    intro A ha
    have he : ¬allNear P A := fun h => hn (hm _ _ (mem_powerset.mp ha) h)
    simp [truth,he]
  intro x hx
  obtain ⟨A,ha,h,hn⟩ := essential hw hm hx
  unfold allNear at hn
  push_neg at hn
  obtain ⟨p,hp,hp'⟩ := hn
  obtain ⟨C,hc,hi,he⟩ := h p hp
  refine ⟨C,hc.trans ha,?_,hi,p,hp,he⟩
  by_contra hn
  exact hp' ⟨C,fun y hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy),hc hy⟩,hi,he⟩

theorem active_component (hw : W ∈ family D (truth (allNear P))) (hc : C ∈ components W) :
    ∃ p ∈ P, near p C := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨A,ha,ha',hi,p,hp,h⟩ := (near_support hw).2 x hx
  exact ⟨p,hp,near_mono (fun y hy => (island_closed hi ha ha' hy).mp (piece_self hx)) h⟩

theorem axis_bound (hs : separate P) :
    ∃ d, Set.InjOn (coord d) (↑P : Set Point) := by
  rcases hs with h | h
  · exact ⟨true,fun a ha b hb e => Classical.byContradiction fun h' => h a ha b hb h' e⟩
  · exact ⟨false,fun a ha b hb e => Classical.byContradiction fun h' => h a ha b hb h' e⟩

/-- Column and row versions share the same maximum-coordinate argument. -/
theorem coverage (hs : separate P) (hi : island touch C) :
    (P.filter fun p => near p C).card ≤ 3*C.card := by
  obtain ⟨d,hd⟩ := axis_bound hs
  let S := P.filter fun p => near p C
  rcases S.eq_empty_or_nonempty with h | h
  · change S.card ≤ _
    simp [h]
  obtain ⟨p,hp,hl⟩ := exists_min_image S (coord d) h
  obtain ⟨q,hq,hu⟩ := exists_max_image S (coord d) h
  obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hp).2
  obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hq).2
  have hf : ∀ u v, touch u v → coord d v ≤ coord d u + 1 := by
    intro u v ht
    cases d
    · exact ht.2.2.2
    · exact ht.2.1
  have hspan := (axis_span _ hf (hi.2 x hx y hy) hx hy).trans
    (Nat.add_le_add_left (show (C.image (coord d)).card ≤ C.card from card_image_le) _)
  have he : coord d q + 1 ≤ coord d p + 3*C.card := by
    unfold blockGap natDist at hx' hy'
    cases d <;> simp only [coord, Bool.false_eq_true,ite_false,ite_true] at hspan ⊢ <;> omega
  have hsub : S.image (coord d) ⊆ Icc (coord d p) (coord d q) := by
    intro j hj
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨hl _ hu',hu _ hu'⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn (hd.mono (show (↑S : Set Point) ⊆ ↑P from
    fun _ h => (mem_filter.mp h).1)),Nat.card_Icc] at hc
  change S.card ≤ _
  omega

theorem three_times (hs : separate P) (hw : W ∈ family D (truth (allNear P))) :
    P.card ≤ 3*W.card := by
  let f := fun C => P.filter fun p => near p C
  have he : P ⊆ (components W).biUnion f := by
    intro p hp
    obtain ⟨C,hc,h⟩ := component_iff.mp ((near_support hw).1 p hp)
    exact mem_biUnion.mpr ⟨C,hc,mem_filter.mpr ⟨hp,h⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  rw [← components_sum W, mul_sum]
  exact sum_le_sum fun _ h => coverage hs (component_prop h).2

end
end Paper.ReviewWhole
