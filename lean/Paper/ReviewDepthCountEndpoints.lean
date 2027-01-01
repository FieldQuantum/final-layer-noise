import Paper.ReviewDepthCountMatrix

/-!
# Accounting for the endpoints of merged side intervals

Only a change of the union indicator contributes a connecting segment.
Each such endpoint creates at most two turns and costs at most the depth
of that side in exposed edges. This account precedes the coarser bound by
the original number of incidences.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {t s z j d : ℤ} {e : Bool}

def jumps (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :=
  (marks I a).filter fun p => Jump V I a p.1 p.2

theorem jump_mem (hj : Jump V I a f j) : (f,j) ∈ jumps V I a :=
  mem_filter.mpr ⟨hj.mem,hj⟩

theorem jumps_bound (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :
    (jumps V I a).card ≤ 2*I.card :=
  (card_filter_le _ _).trans (marks_card I a)

def bends (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :=
  four (fun f => {corner V I a f.normal f.high}) ∪
    (jumps V I a).biUnion fun p => {bend V p.1 p.2 0, bend V p.1 p.2 (depth a p.1.normal)}

theorem bend_of_jump (hj : Jump V I a f j) (hd : d = 0 ∨ d = depth a f.normal) :
    bend V f j d ∈ bends V I a := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨(f,j),jump_mem hj,?_⟩)
  rcases hd with rfl|rfl <;> simp

theorem bend_face (h : Slice ℓ V I a)
    (hh : hit (active V I a) false (line true z t)) (hs : s = t ∨ s = t-1)
    (hc : Cross (active V I a) true e z s)
    (hz : z = level V I a ⟨true,e⟩ s) : line true z t ∈ bends V I a := by
  obtain ⟨hn,ht⟩ := line_cell.mp hc.1
  have hr := (h.corner_band (collar_of_level hz hn.outer) (t:=s)).mp ht
  by_cases hl : t = endpoint V I a ⟨true,e⟩ false
  · rw [hz,show s = t by omega,hl]
    exact mem_union_left _ (mem_four (f:=⟨e,false⟩) (mem_singleton_self _))
  by_cases hu : t = endpoint V I a ⟨true,e⟩ true
  · rw [hz,show s = t-1 by omega,hu]
    exact mem_union_left _ (mem_four (f:=⟨e,true⟩) (mem_singleton_self _))
  by_cases hj : Jump V I a ⟨true,e⟩ t
  · rw [hz]
    refine bend_of_jump hj ?_
    unfold offset
    split <;> simp
  have hd : Clear V I a ⟨true,e⟩ t 0 := by
    refine ⟨by omega,by omega,?_⟩
    intro j he he'
    exact hj ((show j = t by omega) ▸ he)
  have hp := h.face_plane (by decide) hd
  rw [hd.cap_eq (s:=s) (by unfold BoxNear; omega),←hz] at hp
  exact (hp.no_hit hh).elim

theorem bend_connector (h : Slice ℓ V I a)
    (hh : hit (active V I a) false (line true z t)) (hs : s = t ∨ s = t-1)
    (hj : Jump V I a ⟨false,e⟩ z) (hm : strip V a ⟨false,e⟩ s) :
    line true z t ∈ bends V I a := by
  have hd := hm.depth_bounds hs
  by_cases hc : vertexDepth V ⟨false,e⟩ t = 0 ∨
      vertexDepth V ⟨false,e⟩ t = depth a (⟨false,e⟩ : Face).normal
  · have he := bend_of_jump hj hc
    rw [bend,place_depth] at he
    exact he
  have hp := h.jump_plane (k:=0) (d:=vertexDepth V ⟨false,e⟩ t) (by decide) hj (by omega)
  rw [place_depth] at hp
  exact (hp.no_hit hh).elim

theorem turns_at_jumps (h : Slice ℓ V I a) :
    (turns (active V I a)).card ≤ 4 + 2*(jumps V I a).card := by
  have hs : turns (active V I a) ⊆ bends V I a := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_turns.mp hv
    obtain ⟨s,e,hs,hc⟩ := h₁.cross
    rcases hc.kind with hz|⟨m,hj,_,hm⟩
    · exact bend_face h (z:=v.1) (t:=v.2) h₂ hs hc hz
    · exact bend_connector h (e:=m) (z:=v.1) (t:=v.2) h₂ hs hj hm
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact four_card _ (fun _ => 1) (by intro f; simp)
  · refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 2) ?_).trans ?_)
    · intro p _
      exact (card_insert_le _ _).trans (by simp)
    · rw [sum_const,smul_eq_mul,mul_comm]

def rim (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :=
  four (fun f => (Ico (foot V (!f.normal)) (top V (!f.normal))).image (faceWall V I a f)) ∪
    (jumps V I a).biUnion (fun p =>
      (Icc 1 (depth a p.1.normal)).image (jumpWall V p.1 p.2))

theorem perimeter_at_jumps (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :
    perimeter (active V I a) ≤ 2*((V.axis true).card + (V.axis false).card) +
      ∑ p ∈ jumps V I a, a p.1.normal := by
  have hs : boundary (active V I a) ⊆ rim V I a := by
    intro q hq
    obtain ⟨b,e,z,t,rfl,hc⟩ := exposed_iff.mp (mem_boundary.mp hq)
    rcases hc.kind with he|⟨m,hj,_,ht⟩
    · have ho := (line_cell.mp hc.1).2.outer
      rw [he]
      exact mem_union_left _ (mem_four (f:=⟨b,e⟩) (mem_image_of_mem _ (mem_Ico.mpr ho)))
    · obtain ⟨d,hd,hd',he⟩ := ht.index
      refine mem_union_right _ (mem_biUnion.mpr ⟨_,jump_mem hj,?_⟩)
      refine mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,hd'⟩,?_⟩
      simp only [jumpWall,Bool.not_not,←he]
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine four_card _ (fun b => (V.axis b).card) ?_
    intro f
    refine card_image_le.trans ?_
    simp only [Int.card_Ico,Box.card_axis]
    unfold foot top
    omega
  · refine card_biUnion_le.trans (sum_le_sum ?_)
    intro p _
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    unfold depth
    omega

end
end Paper.ContourShape.Corners
