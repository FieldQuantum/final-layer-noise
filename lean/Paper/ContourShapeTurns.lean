import Paper.ContourShapePerimeter

/-!
# Turns of the exposed boundary

A turn is a common endpoint of an exposed horizontal and an exposed
vertical edge. There are at most four translated original corners.
Every other turn has to lie at an endpoint of a connector.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)
noncomputable section

def ends : Edge → Finset Vertex :=
  Sym2.lift ⟨fun x y => {x,y},fun x y => pair_comm x y⟩

def hit (W : Finset Point) (b : Bool) (v : Vertex) : Prop :=
  ∃ s : ℤ, (s = axis (!b) v ∨ s = axis (!b) v - 1) ∧
    wall b (axis b v) s ∈ boundary W

open scoped Classical in
def turns (W : Finset Point) :=
  ((boundary W).biUnion ends).filter fun v => hit W true v ∧ hit W false v

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {W : Finset Point} {b c e : Bool} {z t r s j d : ℤ} {v : Vertex} {f : Face}

theorem wall_inj (he : wall b z t = wall c r s) : b = c ∧ z = r ∧ t = s := by
  cases b <;> cases c <;> simp only [wall,line,Bool.false_eq_true,↓reduceIte,
    Sym2.eq_iff,Prod.mk.injEq] at he ⊢ <;> first | omega | exact ⟨trivial,by omega,by omega⟩

theorem wall_boundary_iff :
    wall b z t ∈ boundary W ↔ ∃ e, Cross W b e z t := by
  rw [mem_boundary,exposed_iff]
  constructor
  · rintro ⟨c,e,r,s,he,hc⟩
    obtain ⟨rfl,rfl,rfl⟩ := wall_inj he
    exact ⟨e,hc⟩
  · rintro ⟨e,hc⟩
    exact ⟨b,e,z,t,rfl,hc⟩

theorem mem_turns : v ∈ turns W ↔ hit W true v ∧ hit W false v := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨s,hs,hw⟩ := h.1
  refine mem_biUnion.mpr ⟨_,hw,?_⟩
  rcases hs with rfl | rfl <;> simp [ends,wall,line,axis]

theorem hit.cross (h : hit W b v) :
    ∃ s e, (s = axis (!b) v ∨ s = axis (!b) v - 1) ∧ Cross W b e (axis b v) s := by
  obtain ⟨s,hs,hw⟩ := h
  obtain ⟨e,he⟩ := wall_boundary_iff.mp hw
  exact ⟨s,e,hs,he⟩

theorem Plane.no_hit (hp : Plane W b z t 0) (hh : hit W (!b) (line b z t)) : False := by
  obtain ⟨s,e,hs,hc⟩ := hh.cross
  simp only [Bool.not_not,axis_line,axis_other] at hs hc
  exact hp.parallel (r:=s) (s:=t) (by unfold BoxNear; omega) (by simp) hc

def corner (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (e c : Bool) :=
  let f : Face := ⟨true,e⟩
  let t := endpoint V I a f c
  line true (level V I a f (inward c t)) t

def bend (V : Box) (f : Face) (j d : ℤ) :=
  line f.normal (place V f d) j

def turnCover (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :=
  four (fun f => {corner V I a f.normal f.high}) ∪
    (marks I a).biUnion fun p => {bend V p.1 p.2 0, bend V p.1 p.2 (depth a p.1.normal)}

theorem turnCover_card (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :
    (turnCover V I a).card ≤ 4+4*I.card := by
  refine (card_union_le _ _).trans ((Nat.add_le_add
    (four_card _ (fun _ => 1) (by intro f; simp))
    (mark_union_le I a _ 2 ?_)).trans ?_)
  · intro p
    exact (card_insert_le _ _).trans (by simp)
  · simp only
    omega

theorem corner_mem (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (e c : Bool) :
    corner V I a e c ∈ turnCover V I a :=
  mem_union_left _ (mem_four (f:=⟨e,c⟩) (mem_singleton_self _))

theorem bend_mem (hj : Jump V I a f j) (hd : d = 0 ∨ d = depth a f.normal) :
    bend V f j d ∈ turnCover V I a := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨(f,j),hj.mem,?_⟩)
  rcases hd with rfl | rfl <;> simp

theorem jump_level_mem (hj : Jump V I a f j) (s : ℤ) :
    line f.normal (level V I a f s) j ∈ turnCover V I a := by
  have hd : offset I a f s = 0 ∨ offset I a f s = depth a f.normal := by
    unfold offset
    split <;> simp
  exact bend_mem hj hd

theorem Slice.turn_face (h : Slice ℓ V I a)
    (hh : hit (active V I a) false (line true z t))
    (hs : s = t ∨ s = t-1)
    (hc : Cross (active V I a) true e z s)
    (hz : z = level V I a ⟨true,e⟩ s) :
    line true z t ∈ turnCover V I a := by
  obtain ⟨hn,ht⟩ := line_cell.mp hc.1
  have hr := (h.corner_band (collar_of_level hz hn.outer) (t:=s)).mp ht
  by_cases hl : t = endpoint V I a ⟨true,e⟩ false
  · have he : s = t := by omega
    rw [hz,he,hl]
    exact corner_mem V I a e false
  by_cases hu : t = endpoint V I a ⟨true,e⟩ true
  · have he : s = t-1 := by omega
    rw [hz,he,hu]
    exact corner_mem V I a e true
  by_cases hj : Jump V I a ⟨true,e⟩ t
  · rw [hz]
    exact jump_level_mem hj s
  have hd : Clear V I a ⟨true,e⟩ t 0 := by
    refine ⟨by omega,by omega,?_⟩
    intro j he he'
    have : j = t := by omega
    exact hj (this ▸ he)
  have hp := h.face_plane (by decide) hd
  rw [hd.cap_eq (s:=s) (by unfold BoxNear; omega),←hz] at hp
  exact (hp.no_hit hh).elim

theorem strip.depth_bounds (hm : strip V a f s) (hs : s = t ∨ s = t-1) :
    0 ≤ vertexDepth V f t ∧ vertexDepth V f t ≤ depth a f.normal := by
  unfold strip at hm
  unfold vertexDepth
  split at hm <;> split <;> first | contradiction | omega

theorem Slice.turn_jump (h : Slice ℓ V I a)
    (hh : hit (active V I a) false (line true z t))
    (hs : s = t ∨ s = t-1)
    (hj : Jump V I a ⟨false,e⟩ z) (hm : strip V a ⟨false,e⟩ s) :
    line true z t ∈ turnCover V I a := by
  have hd := hm.depth_bounds hs
  by_cases hc : vertexDepth V ⟨false,e⟩ t = 0 ∨
      vertexDepth V ⟨false,e⟩ t = depth a (⟨false,e⟩ : Face).normal
  · have he := bend_mem hj hc
    rw [bend,place_depth] at he
    exact he
  have hp := h.jump_plane (k:=0) (d:=vertexDepth V ⟨false,e⟩ t) (by decide) hj (by omega)
  rw [place_depth] at hp
  exact (hp.no_hit hh).elim

theorem Slice.turns_subset (h : Slice ℓ V I a) :
    turns (active V I a) ⊆ turnCover V I a := by
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_turns.mp hv
  obtain ⟨s,e,hs,hc⟩ := h₁.cross
  rcases hc.kind with hz | ⟨m,hj,_,hm⟩
  · exact h.turn_face (z:=v.1) (t:=v.2) h₂ hs hc hz
  · exact h.turn_jump (e:=m) (z:=v.1) (t:=v.2) h₂ hs hj hm

theorem Slice.turns_le (h : Slice ℓ V I a) :
    (turns (active V I a)).card ≤ 4+4*I.card :=
  (card_le_card h.turns_subset).trans (turnCover_card V I a)

end
end Paper.ContourShape
