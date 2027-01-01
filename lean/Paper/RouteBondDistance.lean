import Paper.RouteDual

/-!
# The short-rim case and all unread sites

The same boundary may witness several unread sites. The construction
therefore returns one path per site without imposing disjointness.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer
open Paper.CycleCircuit (blockGap)
open Paper.ReviewWhole (full no_full both_full one_full allNear)

variable {n R : ℕ} {a b p : Point} {V A B P : Finset Point}

theorem short_case_path (hv : V ⊆ grid n) (ha : a ∈ V) (hb : b ∈ V) (hi : island touch V)
    (hp : p ∈ grid n \ V) (hr : spanAtLeast a b R)
    (hw : island touch (rim (grid n) V)) (hs : (rim (grid n) V).card < R) :
    let W := rim (grid n) V
    ∃ x ∈ W, ∃ y ∈ W, ∃ l, x.2 = p.2 ∧ y.1 = p.1 ∧ SimplePath touch W x y l ∧
      blockGap p x ≤ blockGap x y ∧ blockGap x y ≤ l.length ∧ l.length ≤ W.card - 1 := by
  intro W
  obtain ⟨d,hd⟩ := hr
  have hf : full n d V := by
    by_contra h
    exact (not_le_of_gt hs) ((Nat.le_succ R).trans (no_full hv h ha hb hi hd))
  have hf' : ¬full n d (grid n \ V) := by
    intro h
    have hn : R ≤ n := by
      have := coord_lt d (hv ha)
      have := coord_lt d (hv hb)
      omega
    exact (not_le_of_gt hs) (hn.trans (both_full hf h))
  obtain ⟨x,hx,y,hy,l,h₁,h₂,hl,_,he,hg,hd',hn⟩ := crossing_path hw (one_full hp hf hf')
  exact ⟨x,hx,y,hy,l,h₁,h₂,hl,he.trans_le hg,hd',hn⟩

/-- If there is no long group of defects, every unread site has a
path witness using exactly the rim of the two component searches. -/
theorem simultaneous_paths (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hr : spanAtLeast a b R)
    (hp : P ⊆ grid n \ A) (hm : markedBoundary (grid n) A B) (hg : ¬largeEvent R B) :
    ∀ p ∈ P,
      let U := piece side (grid n \ A) p
      let V := piece touch (grid n \ U) a
      let W := rim (grid n) V
      W ⊆ B ∧ island touch W ∧
      ∃ x ∈ W, ∃ y ∈ W, ∃ l, x.2 = p.2 ∧ y.1 = p.1 ∧ SimplePath touch W x y l ∧
        blockGap p x ≤ blockGap x y ∧ blockGap x y ≤ l.length ∧ l.length ≤ W.card - 1 := by
  intro p hP U V W
  obtain ⟨hv,ha',hb',hn,hi,_,he,hB,hw,_⟩ := RouteDual.path_boundary ha hb hs hab (hp hP) hm
  rw [he] at hB hw
  have hshort : W.card < R := Nat.lt_of_not_ge fun h => hg ⟨W,hB,hw,h⟩
  exact ⟨hB,hw,short_case_path hv ha' hb' hi
    (mem_sdiff.mpr ⟨(mem_sdiff.mp (hp hP)).1,hn⟩) hr hw hshort⟩

theorem holes_of_no_long (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hr : spanAtLeast a b R)
    (hp : P ⊆ grid n \ A) (hm : markedBoundary (grid n) A B) (hg : ¬largeEvent R B) :
    allNear P B := by
  intro p hP
  obtain ⟨hB,hw,x,hx,_,_,_,_,_,_,h₁,h₂,h₃⟩ :=
    simultaneous_paths ha hb hs hab hr hp hm hg p hP
  exact ⟨_,hB,hw,x,hx,h₁.trans (h₂.trans (h₃.trans (Nat.sub_le _ _)))⟩

end Paper.RouteBond
