import FinalLayer.Animals

/-! We use a slightly stronger witness than distance to an unread block.
It meets both the row and the column of the block. This is exactly
what the last case of the separation argument constructs. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def meets (p : Point) (C : Finset Point) : Prop :=
  p.1 ∈ C.image Prod.fst ∧ p.2 ∈ C.image Prod.snd

def hasGroup (P : Finset Point → Prop) (S : Finset Point) : Prop :=
  ∃ C ⊆ S, island touch C ∧ P C

def largeEvent (R : ℕ) := hasGroup (fun C => R ≤ C.card)

def holesEvent (P S : Finset Point) : Prop := ∀ p ∈ P, hasGroup (meets p) S

open scoped Classical in
def truth (E : Finset Point → Prop) (S : Finset Point) : ℝ := if E S then 1 else 0

theorem truth_bound (E : Finset Point → Prop) (S : Finset Point) :
    |truth E S| ≤ 1 := by unfold truth; split <;> simp

theorem truth_iff (E : Finset Point → Prop) (S : Finset Point) :
    truth E S = 1 ↔ E S := by
  classical
  simp [truth]

variable {D A W P : Finset Point} {R : ℕ}

theorem essential {J : Finset Point → Prop}
    (h : W ∈ family D (truth J)) (mono : ∀ X Y, X ⊆ Y → J X → J Y)
    {x : Point} (hx : x ∈ W) :
    ∃ T ⊆ W, J T ∧ ¬J (T.erase x) := by
  obtain ⟨S,hs,he⟩ := mob_change h hx
  have hj : J (insert x S) ∧ ¬J S := by
    by_cases ha : J S
    · have hb := mono S (insert x S) (subset_insert _ _) ha
      exact False.elim (he (((truth_iff _ _).mpr hb).trans ((truth_iff _ _).mpr ha).symm))
    by_cases hb : J (insert x S)
    · exact ⟨hb,ha⟩
    exact False.elim (he (by simp [truth,hb,ha]))
  have hn : x ∉ S := fun ha => (mem_erase.mp (hs ha)).1 rfl
  exact ⟨insert x S,insert_subset hx (hs.trans (erase_subset _ _)),hj.1,by
    rw [erase_insert hn]; exact hj.2⟩

theorem large_support (hw : W ∈ family D (truth (largeEvent R))) :
    W.Nonempty ∧ blanket touch W (fun C => R ≤ C.card) := by
  constructor
  · by_contra! he
    apply (mem_filter.mp hw).2
    have h : ¬largeEvent R ∅ := by
      rintro ⟨C,hc,hi,_⟩
      have := hi.1
      rw [subset_empty.mp hc] at this
      simp at this
    rw [not_nonempty_iff_eq_empty.mp he, mob, powerset_empty, sum_singleton]
    simp [truth,h]
  · intro x hx
    have hmono : ∀ X Y, X ⊆ Y → largeEvent R X → largeEvent R Y := by
      rintro X Y h ⟨C,hc,hh⟩
      exact ⟨C,hc.trans h,hh⟩
    obtain ⟨T,ht,⟨C,hc,hi,hr⟩,hn⟩ := essential hw hmono hx
    refine ⟨C,hc.trans ht,?_,hi,hr⟩
    apply Classical.byContradiction
    intro hmiss
    exact hn ⟨C,fun y hy => mem_erase.mpr ⟨fun e => hmiss (e ▸ hy),hc hy⟩,hi,hr⟩

theorem holes_support (hw : W ∈ family D (truth (holesEvent P)))
    (hP : Set.InjOn Prod.fst (↑P : Set Point)) :
    P.card ≤ W.card ∧ blanket touch W (fun C => ∃ p ∈ P, meets p C) := by
  have hmono : ∀ X Y, X ⊆ Y → holesEvent P X → holesEvent P Y := by
    intro X Y h h₀ p hp
    obtain ⟨C,hc,hh⟩ := h₀ p hp
    exact ⟨C,hc.trans h,hh⟩
  have hw' : holesEvent P W := by
    by_contra hn
    apply (mem_filter.mp hw).2
    apply sum_eq_zero
    intro T ht
    have ht' : ¬holesEvent P T := fun h => hn (hmono T W (mem_powerset.mp ht) h)
    simp [truth,ht']
  constructor
  · have hh : P.image Prod.fst ⊆ W.image Prod.fst := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨C,hc,_,h⟩ := hw' p hp
      exact (show C.image Prod.fst ⊆ W.image Prod.fst from image_mono Prod.fst hc) h.1
    rw [← card_image_of_injOn hP]
    exact (card_le_card hh).trans card_image_le
  · intro x hx
    obtain ⟨T,ht,ht',hn⟩ := essential hw hmono hx
    unfold holesEvent at hn
    push_neg at hn
    obtain ⟨p,hp,hp'⟩ := hn
    obtain ⟨C,hc,hi,hm⟩ := ht' p hp
    refine ⟨C,hc.trans ht,?_,hi,p,hp,hm⟩
    apply Classical.byContradiction
    intro hmiss
    exact hp' ⟨C,fun y hy => mem_erase.mpr ⟨fun e => hmiss (e ▸ hy),hc hy⟩,hi,hm⟩

theorem axis_span {S : Finset Point} {a b : Point} (f : Point → ℕ)
    (hf : ∀ x y, touch x y → f y ≤ f x+1) (h : linked touch S a b)
    (ha : a ∈ S) (_hb : b ∈ S) : f b + 1 ≤ f a + (S.image f).card := by
  have hs : Icc (f a) (f b) ⊆ S.image f := by
    intro z hz
    obtain ⟨hza,hzb⟩ := mem_Icc.mp hz
    by_contra hn
    have he : ∀ x ∈ S, f x ≠ z := fun x hx e => hn (mem_image.mpr ⟨x,hx,e⟩)
    have hc : ConstantOnEdges touch S (fun x => f x < z) := by
      intro x hx y hy hxy
      have := hf x y hxy
      have := hf y x (touch_symm hxy)
      have := he x hx
      have := he y hy
      omega
    have h₀ := h _ hc
    have := he a ha
    omega
  have := card_le_card hs
  rw [Nat.card_Icc] at this
  omega

def arc (p : Point) (s : ℕ) : Finset Point :=
  ({p.1} : Finset ℕ) ×ˢ Icc (p.2-s) (p.2+s)

theorem arc_size (p : Point) (s : ℕ) : (arc p s).card ≤ 3^s := by
  rw [arc,card_product,card_singleton,one_mul,Nat.card_Icc]
  have he : 2*s+1 ≤ 3^s := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ]; omega
  omega

theorem anchor {p : Point} (h : meets p A) (hi : island touch A) :
    ∃ x ∈ arc p A.card, x ∈ A := by
  obtain ⟨x,hx,hx'⟩ := mem_image.mp h.1
  obtain ⟨y,hy,hy'⟩ := mem_image.mp h.2
  have he := axis_span Prod.snd (fun _ _ ha => ha.2.2.2) (hi.2 x hx y hy) hx hy
  have he' := axis_span Prod.snd (fun _ _ ha => ha.2.2.2) (hi.2 y hy x hx) hy hx
  have hc : (A.image Prod.snd).card ≤ A.card := card_image_le
  refine ⟨x,mem_product.mpr ⟨mem_singleton.mpr hx',mem_Icc.mpr ?_⟩,hx⟩
  omega

end
end FinalLayer
