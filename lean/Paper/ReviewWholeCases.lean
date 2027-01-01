import Paper.ReviewWholePlanar

/-! # SM S3, rows at a boundary and the exact distance event -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset FinalLayer
open Paper.CoarseGrid (natDist)
open Paper.CycleCircuit (blockGap)
noncomputable section

variable {n R : ℕ} {d : Bool} {p a b : Point} {V A C B P : Finset Point}

def full (n : ℕ) (d : Bool) (V : Finset Point) :=
  ∃ k < n, ∀ j < n, atLine d k j ∈ V

def near (p : Point) (C : Finset Point) := ∃ x ∈ C, blockGap p x ≤ C.card

def allNear (P B : Finset Point) := ∀ p ∈ P, hasGroup (near p) B

/-- A row containing points of V, without a cut, must be full. -/
theorem cut (hv : V ⊆ grid n) (h : ¬full n d V) :
    V.image (coord d) ⊆ (rim (grid n) V).image (coord d) := by
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  by_contra he
  have hi := coord_lt d (hv hx)
  apply h
  exact ⟨_,hi,fun j hj =>
    (uniform_line hi he (hv hx) (line_grid hi hj) rfl (by cases d <;> rfl)).mp hx⟩

/-- Case 1. The visited rows are distinct witnesses on the rim. -/
theorem no_full (hv : V ⊆ grid n) (h : ¬full n d V)
    (ha : a ∈ V) (hb : b ∈ V) (hi : island touch V)
    (hr : coord d a + R ≤ coord d b ∨ coord d b + R ≤ coord d a) :
    R+1 ≤ (rim (grid n) V).card := by
  have hf : ∀ x y, touch x y → coord d y ≤ coord d x + 1 := by
    intro x y ht
    cases d
    · exact ht.2.2.2
    · exact ht.2.1
  have h₁ := axis_span _ hf (hi.2 a ha b hb) ha hb
  have h₂ := axis_span _ hf (hi.2 b hb a ha) hb ha
  exact le_trans (by omega : R+1 ≤ (V.image (coord d)).card)
    ((card_le_card (cut hv h)).trans card_image_le)

theorem every_cross {V : Finset Point} (h : full n d V) (j : ℕ) (hj : j < n) :
    ∃ x ∈ V, x ∈ grid n ∧ coord (!d) x = j := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨atLine d k j,h j hj,line_grid hk hj,by cases d <;> rfl⟩

/-- Case 2. Crossing between full rows produces a separate cut in each column. -/
theorem both_full (h : full n d V) (h' : full n d (grid n \ V)) :
    n ≤ (rim (grid n) V).card := by
  have hs : range n ⊆ (rim (grid n) V).image (coord (!d)) := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨x,hx,hg,h₁⟩ := every_cross h j hj'
    obtain ⟨y,hy,hg',h₂⟩ := every_cross h' j hj'
    by_contra he
    exact (mem_sdiff.mp hy).2 ((uniform_line hj' he hg hg' h₁ h₂).mp hx)
  exact (card_range n).symm.le.trans ((card_le_card hs).trans card_image_le)

/-- Case 3. Crossings in both lines through p are on the same rim. -/
theorem one_full (hp : p ∈ grid n \ V)
    (h : full n d V) (h' : ¬full n d (grid n \ V)) :
    meets p (rim (grid n) V) := by
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hp
  have hc : coord (!d) p ∈ (rim (grid n) V).image (coord (!d)) := by
    obtain ⟨x,hx,hg',h₁⟩ := every_cross h _ (coord_lt (!d) hg)
    by_contra he
    exact hn ((uniform_line (coord_lt _ hg) he hg' hg h₁ rfl).mp hx)
  have hr : coord d p ∈ (rim (grid n) V).image (coord d) := by
    by_contra he
    have hi := coord_lt d hg
    apply h'
    refine ⟨_,hi,fun j hj => mem_sdiff.mpr ⟨line_grid hi hj,?_⟩⟩
    exact fun hx => hn ((uniform_line hi he (line_grid hi hj) hg (by cases d <;> rfl) rfl).mp hx)
  cases d
  · exact ⟨hc,hr⟩
  · exact ⟨hr,hc⟩

theorem near_strict (hi : island touch C) (hm : meets p C) :
    ∃ a ∈ C, blockGap p a ≤ C.card - 1 := by
  obtain ⟨x,hx,h₁⟩ := mem_image.mp hm.1
  obtain ⟨y,hy,h₂⟩ := mem_image.mp hm.2
  have he := axis_span Prod.snd (fun _ _ ht => ht.2.2.2) (hi.2 x hx y hy) hx hy
  have he' := axis_span Prod.snd (fun _ _ ht => ht.2.2.2) (hi.2 y hy x hx) hy hx
  have hc : (C.image Prod.snd).card ≤ C.card := card_image_le
  refine ⟨x,hx,?_⟩
  unfold blockGap natDist
  omega

/-- The planar separation statement, with the manuscript's maximum-distance test. -/
theorem planar (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hr : spanAtLeast a b R)
    (hp : P ⊆ grid n \ A) (hm : markedBoundary (grid n) A B) :
    largeEvent R B ∨ allNear P B := by
  by_cases hg : largeEvent R B
  · exact Or.inl hg
  right
  intro p hP
  let U := piece side (grid n \ A) p
  let V := piece touch (grid n \ U) a
  let W := rim (grid n) V
  obtain ⟨hv,ha',hb',hn,hi,_,_,hc,hb''⟩ := path_boundary ha hb hs hab (hp hP) hm
  have hw : W.card < R := Nat.lt_of_not_ge fun h => hg ⟨W,hb'',hc,h⟩
  obtain ⟨d,hd⟩ := hr
  have hf : full n d V := by
    by_contra h
    exact (not_le_of_gt hw) ((Nat.le_succ R).trans (no_full hv h ha' hb' hi hd))
  have hf' : ¬full n d (grid n \ V) := by
    intro h
    have hR : R ≤ n := by
      have := coord_lt d (hs ha)
      have := coord_lt d (hs hb)
      omega
    exact (not_le_of_gt hw) (hR.trans (both_full hf h))
  have hh := one_full (mem_sdiff.mpr ⟨(mem_sdiff.mp (hp hP)).1,hn⟩) hf hf'
  obtain ⟨x,hx,hx'⟩ := near_strict hc hh
  exact ⟨W,hb'',hc,x,hx,hx'.trans (Nat.sub_le _ _)⟩

end
end Paper.ReviewWhole
