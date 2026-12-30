import Paper.RouteDualTraversal
import Paper.ReviewWholeCases

/-!
# SM 1332–1391. The path-facing boundary via the ordered dual traversal

This proof uses the two specified component searches. Its outside
connectivity argument attaches each leftover side component to the
empty component. The rim is obtained as the sequence of inside endpoints
of the dual cycle.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open Paper.CycleCircuit (blockGap)
open Paper.CoarseGrid (natDist)
open scoped Classical
noncomputable section

variable {n R : ℕ} {A B P : Finset Point} {a b p : Point}

/-- All of the occupied component containing a survives, including every
vertex of an occupied path from a to b. On a crossing, it is precisely
the outside endpoint that belongs to the first empty component. -/
theorem searches (ha : a ∈ A) (hs : A ⊆ grid n) (hp : p ∈ grid n \ A) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    V ⊆ grid n ∧ piece touch A a ⊆ V ∧ p ∉ V ∧ island touch V ∧
      island side (grid n \ V) ∧ (∀ e ∈ cut n V, e.2 ∈ U) := by
  intro U V
  have hu : U ⊆ grid n \ A := piece_subset
  have hv : V ⊆ grid n \ U := piece_subset
  have h₀ : A ⊆ grid n \ U := fun _ h =>
    mem_sdiff.mpr ⟨hs h,fun h' => (mem_sdiff.mp (hu h')).2 h⟩
  refine ⟨hv.trans sdiff_subset,?_,fun h => (mem_sdiff.mp (hv h)).2 (piece_self hp),
    piece_island touch (h₀ ha),attached_exterior (hu.trans sdiff_subset) (piece_island side hp) a,?_⟩
  · intro x hx
    obtain ⟨hx,hax⟩ := piece_mem.mp hx
    exact piece_mem.mpr ⟨h₀ hx,linked_mono hax h₀⟩
  · intro e he
    obtain ⟨hx,hy,hxy⟩ := mem_cut.mp he
    by_contra hn
    have hy' : e.2 ∈ grid n \ U := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,hn⟩
    exact (mem_sdiff.mp hy).2 ((piece_closed (hv hx) hy' hxy.1).mp hx)

/-- Here W is defined by contact with U, exactly as in the two searches.
It is the full rim, is marked, and has a connected traversal. Its edge
sequence starts at the exterior whenever that face is visited. -/
theorem path_boundary (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hp : p ∈ grid n \ A)
    (hm : markedBoundary (grid n) A B) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let W := V.filter fun x => ∃ y ∈ U, side x y
    V ⊆ grid n ∧ a ∈ V ∧ b ∈ V ∧ p ∉ V ∧ island touch V ∧ island side (grid n \ V) ∧
      W = rim (grid n) V ∧ W ⊆ B ∧ island touch W ∧
      ∃ (start : Face) (l : List Edge) (s : List Face),
        Walk (ends n V) start l s start ∧ l ≠ [] ∧ l.Nodup ∧ l.toFinset = cut n V ∧
        s.Nodup ∧ none ∉ s.tail ∧ (none = start ∨ none ∉ s) ∧
        l.Chain' (fun e f => ∃ q, q ≠ none ∧ Inc (ends n V) e q ∧ Inc (ends n V) f q) ∧
        (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = W := by
  intro U V W
  obtain ⟨hv,hsub,hn,hi,ho,he⟩ := searches ha hs hp
  have hu : U ⊆ grid n \ A := piece_subset
  have hv' : V ⊆ grid n \ U := piece_subset
  have hu' : U ⊆ grid n \ V := fun _ h =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (hu h)).1,fun hvx => (mem_sdiff.mp (hv' hvx)).2 h⟩
  have hw : W = rim (grid n) V := by
    ext x
    rw [rim_mem,show x ∈ W ↔ x ∈ V ∧ ∃ y ∈ U, side x y from mem_filter]
    constructor
    · rintro ⟨hx,y,hy,hxy⟩
      exact ⟨hx,y,hu' hy,hxy⟩
    · rintro ⟨hx,y,hy,hxy⟩
      exact ⟨hx,y,he (x,y) (mem_cut.mpr ⟨hx,hy,hxy⟩),hxy⟩
  have hmark : W ⊆ B := by
    intro x hx
    obtain ⟨hx,y,hy,hxy⟩ := mem_filter.mp hx
    refine hm x ?_ y (hu hy) hxy
    by_contra hxa
    have hx' : x ∈ grid n \ A := mem_sdiff.mpr ⟨hv hx,hxa⟩
    exact (mem_sdiff.mp (hv' hx)).2 ((piece_closed hx' (hu hy) hxy).mpr hy)
  refine ⟨hv,hsub (piece_self ha),hsub (piece_mem.mpr ⟨hb,hab⟩),hn,hi,ho,hw,hmark,?_⟩
  rw [hw]
  exact ⟨rim_connected hv hi ho,ordered_cut hv hi ho⟩

/-- The same ordered set carries all three printed alternatives. In
the third case a simple path links the two crossings inside it. -/
theorem ordered_witness (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hr : spanAtLeast a b R)
    (hp : p ∈ grid n \ A) (hm : markedBoundary (grid n) A B) :
    ∃ W ⊆ B, island touch W ∧
      (∃ l : List Edge, l.Nodup ∧ (l.map Prod.fst).Chain' touch ∧
        (l.map Prod.fst).toFinset = W) ∧
      (R+1 ≤ W.card ∨ n ≤ W.card ∨
        ∃ x ∈ W, ∃ y ∈ W, ∃ t, x.2 = p.2 ∧ y.1 = p.1 ∧ SimplePath touch W x y t ∧
          blockGap p x = natDist x.1 p.1 ∧ natDist x.1 p.1 ≤ blockGap x y ∧
          blockGap x y ≤ t.length ∧ t.length ≤ W.card-1) := by
  let U := piece side (grid n \ A) p
  let V := piece touch (grid n \ U) a
  obtain ⟨hv,ha',hb',hn,hi,_,hw,hmark,hc,_,l,_,_,_,hl,_,_,_,_,_,ht,hlw⟩ :=
    path_boundary ha hb hs hab hp hm
  rw [hw] at hmark hc hlw
  refine ⟨rim (grid n) V,hmark,hc,⟨l,hl,ht,hlw⟩,?_⟩
  obtain ⟨d,hd⟩ := hr
  by_cases hf : ReviewWhole.full n d V
  · by_cases hg : ReviewWhole.full n d (grid n \ V)
    · exact .inr (.inl (ReviewWhole.both_full hf hg))
    · have hmeets := ReviewWhole.one_full (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hn⟩) hf hg
      obtain ⟨x,hx,y,hy,t,hx',hy',ht',_,hg'⟩ := crossing_path hc hmeets
      exact .inr (.inr ⟨x,hx,y,hy,t,hx',hy',ht',hg'⟩)
  · exact .inl (ReviewWhole.no_full hv hf ha' hb' hi hd)

/-- The ordered dual witnesses yield the planar separation implication. -/
theorem planar (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hr : spanAtLeast a b R)
    (hp : P ⊆ grid n \ A) (hm : markedBoundary (grid n) A B) :
    largeEvent R B ∨ ReviewWhole.allNear P B := by
  by_cases hg : largeEvent R B
  · exact .inl hg
  right
  intro p hP
  obtain ⟨W,hW,hi,_,hw⟩ := ordered_witness ha hb hs hab hr (hp hP) hm
  have hsmall : W.card < R := Nat.lt_of_not_ge fun h => hg ⟨W,hW,hi,h⟩
  obtain ⟨d,hd⟩ := hr
  have h₁ := coord_lt d (hs ha)
  have h₂ := coord_lt d (hs hb)
  rcases hw with h|h|⟨x,hx,y,_,t,_,_,_,he,hl,ht,hc⟩
  · omega
  · omega
  · exact ⟨W,hW,hi,x,hx,he.le.trans (hl.trans (ht.trans (hc.trans (Nat.sub_le _ _))))⟩

end
end Paper.RouteDual
