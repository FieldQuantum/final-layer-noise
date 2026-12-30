import Paper.RouteBond
import Paper.ReviewWholeCases
import Mathlib.Data.List.Chain

/-!
# Paths on the open grid and the distance to the rim

A path is stored as the starting vertex followed by one vertex for each
step. If a new starting point already occurs on a simple path, keeping
the suffix from that point preserves simplicity.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer
open Paper.CoarseGrid (natDist)
open Paper.CycleCircuit (blockGap)

variable {n : ℕ} {W V : Finset Point} {C : Finset (Point × Point)}
  {E : Point → Point → Prop} {a b x y p : Point} {l : List Point}

/-- A path of exactly l.length steps with no repeated vertex. -/
structure SimplePath (E : Point → Point → Prop) (W : Finset Point)
    (a b : Point) (l : List Point) : Prop where
  inside : ∀ z ∈ a :: l, z ∈ W
  edges : List.Chain' E (a :: l)
  last : (a :: l).getLast? = some b
  distinct : (a :: l).Nodup

theorem SimplePath.suffix (h : SimplePath E W a b l) (hx : x ∈ a :: l) :
    ∃ t, SimplePath E W x b t := by
  obtain ⟨s,t,he⟩ := List.append_of_mem hx
  obtain ⟨hm,hc,hl,hd⟩ := h
  rw [he] at hm hc hl hd
  exact ⟨t,fun z hz => hm z (List.mem_append_right _ hz), (List.chain'_split.mp hc).2,
    (List.getLast?_append_cons s x t).symm.trans hl, (List.nodup_append.mp hd).2.1⟩

theorem SimplePath.prepend (h : SimplePath E W a b l) (hx : x ∈ W) (he : E x a) :
    ∃ t, SimplePath E W x b t := by
  by_cases hm : x ∈ a :: l
  · exact h.suffix hm
  refine ⟨a :: l,?_,List.chain'_cons.mpr ⟨he,h.edges⟩,?_,List.nodup_cons.mpr ⟨hm,h.distinct⟩⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    exact h.inside z hz
  · exact List.getLast?_cons_cons.trans h.last

/-- Every pair joined by a symmetric adjacency relation has a simple
path, constructed by extending or shortening simple paths to b. -/
theorem simple_path (he : ∀ {u v}, E u v → E v u)
    (hab : linked E W a b) (hb : b ∈ W) : ∃ l, SimplePath E W a b l := by
  let f := fun u => ∃ l, SimplePath E W u b l
  have hf : ConstantOnEdges E W f := by
    intro u hu v hv h
    exact ⟨fun ⟨_,ht⟩ => ht.prepend hv (he h),fun ⟨_,ht⟩ => ht.prepend hu h⟩
  exact (hab f hf).mpr ⟨[],by simpa using hb,List.chain'_singleton _,rfl,by simp⟩

theorem SimplePath.steps_le (h : SimplePath E W a b l) : l.length ≤ W.card - 1 := by
  have hs : (a :: l).toFinset ⊆ W :=
    fun z hz => h.inside z (List.mem_toFinset.mp hz)
  have hc := card_le_card hs
  rw [List.toFinset_card_of_nodup h.distinct,List.length_cons] at hc
  omega

/-- An eight-neighbor step can move either coordinate by at most one. -/
theorem gap_le_steps (h : List.Chain' touch (a :: l)) (hl : (a :: l).getLast? = some b) :
    blockGap a b ≤ l.length := by
  induction l generalizing a with
  | nil =>
    have he : a = b := Option.some.inj hl
    simp [he,blockGap,natDist]
  | cons x l ih =>
    obtain ⟨ht,h'⟩ := List.chain'_cons.mp h
    rw [List.getLast?_cons_cons] at hl
    have hh := ih h' hl
    rw [List.length_cons]
    unfold touch at ht
    unfold blockGap natDist at hh ⊢
    omega

theorem simple_eight_path (hi : island touch W) (ha : a ∈ W) (hb : b ∈ W) :
    ∃ l, SimplePath touch W a b l ∧ blockGap a b ≤ l.length ∧ l.length ≤ W.card - 1 := by
  obtain ⟨l,h⟩ := simple_path touch_symm (hi.2 _ ha _ hb) hb
  exact ⟨l,h,gap_le_steps h.edges h.last,h.steps_le⟩

/-- Choose one crossing on each line through p. The distance to the
entire set is the minimum of the block gaps. -/
theorem crossing_path (hi : island touch W) (hm : meets p W) :
    ∃ a ∈ W, ∃ b ∈ W, ∃ l, a.2 = p.2 ∧ b.1 = p.1 ∧ SimplePath touch W a b l ∧
      (W.image (blockGap p)).min' (hi.1.image _) ≤ natDist a.1 p.1 ∧
      blockGap p a = natDist a.1 p.1 ∧ natDist a.1 p.1 ≤ blockGap a b ∧
      blockGap a b ≤ l.length ∧ l.length ≤ W.card - 1 := by
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hm.2
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hm.1
  obtain ⟨l,h,hg,hl⟩ := simple_eight_path hi ha hb
  have he : blockGap p a = natDist a.1 p.1 := by
    unfold blockGap natDist
    omega
  refine ⟨a,ha,b,hb,l,ha',hb',h,?_,he,?_,hg,hl⟩
  · exact (min'_le _ _ (mem_image_of_mem (blockGap p) ha)).trans_eq he
  · unfold blockGap natDist
    omega

end Paper.RouteBond
