import Paper.ContourShapeCount

/-!
# Exposed unit edges of the actual union of squares

The boundary is defined independently of a presentation by profiles. An
edge is exposed precisely when one neighbouring cell is present and one
is absent. The proof covers every such edge by a long-side or connector
index, allowing clipped corners and zero-depth indentations.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)
noncomputable section

def wall (b : Bool) (z t : ℤ) : Edge := s(line b z t,line b z (t+1))

def wallOf (v : Vertex) (f : Face) : Edge :=
  wall f.normal (if f.high then axis f.normal v + 1 else axis f.normal v)
    (axis (!f.normal) v)

def exposed (W : Finset Point) (q : Edge) : Prop :=
  ∃ b z t, q = wall b z t ∧
    ¬ (cell W (line b z t) ↔ cell W (line b (z-1) t))

open scoped Classical in
def boundary (W : Finset Point) :=
  (W.biUnion (fun p => four fun f => {wallOf (pos p) f})).filter (exposed W)

def perimeter (W : Finset Point) := (boundary W).card

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {W : Finset Point} {b e : Bool} {z t d : ℤ} {q : Edge} {f : Face}

theorem exposed_iff :
    exposed W q ↔ ∃ b e z t, q = wall b z t ∧ Cross W b e z t := by
  constructor
  · rintro ⟨b,z,t,rfl,h⟩
    by_cases hc : cell W (line b z t)
    · exact ⟨b,false,z,t,rfl,hc,fun hn => h (iff_of_true hc hn)⟩
    · exact ⟨b,true,z,t,rfl,by by_contra hn; exact h (iff_of_false hc hn),hc⟩
  · rintro ⟨b,e,z,t,rfl,h⟩
    refine ⟨b,z,t,rfl,?_⟩
    cases e
    · exact fun hh => h.2 (hh.mp h.1)
    · exact fun hh => h.2 (hh.mpr h.1)

theorem cell_pos {v : Vertex} (h : cell W v) : ∃ p ∈ W, pos p = v := by
  obtain ⟨hx,hy,hp⟩ := h
  exact ⟨_,hp,by simp [pos,hx,hy]⟩

theorem mem_boundary : q ∈ boundary W ↔ exposed W q := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨b,e,z,t,rfl,hc⟩ := exposed_iff.mp h
  obtain ⟨p,hp,he⟩ := cell_pos hc.1
  refine mem_biUnion.mpr ⟨p,hp,mem_four (f:=⟨b,e⟩) ?_⟩
  cases e <;> simp [wallOf,he,inward]

def faceWall (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) :=
  wall f.normal (level V I a f t) t

def jumpWall (V : Box) (f : Face) (j d : ℤ) :=
  wall (!f.normal) j (inward (!f.high) (place V f d))

theorem strip.index (ht : strip V a f t) :
    ∃ d : ℤ, 1 ≤ d ∧ d ≤ depth a f.normal ∧ t = inward (!f.high) (place V f d) := by
  by_cases he : f.high = true
  · refine ⟨top V f.normal - t,?_⟩
    simp only [strip,inward,place,he,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      at ht ⊢
    omega
  · have he' : f.high = false := Bool.eq_false_iff.mpr he
    refine ⟨t - foot V f.normal + 1,?_⟩
    simp only [strip,inward,place,he',Bool.not_false,Bool.false_eq_true,↓reduceIte]
      at ht ⊢
    omega

theorem boundary_subset :
    boundary (active V I a) ⊆ cover V I a (faceWall V I a) (jumpWall V) := by
  intro q hq
  obtain ⟨b,e,z,t,rfl,hc⟩ := exposed_iff.mp (mem_boundary.mp hq)
  rcases hc.kind with he | ⟨m,hj,_,ht⟩
  · have ho := (line_cell.mp hc.1).2.outer
    rw [he]
    exact cover_face (f:=⟨b,e⟩) (faceWall V I a) (jumpWall V) ho
  · obtain ⟨d,hd,hd',he⟩ := ht.index
    have h := cover_jump (faceWall V I a) (jumpWall V) hj ⟨hd,hd'⟩
    simp only [jumpWall,Bool.not_not,←he] at h
    exact h

theorem Slice.perimeter_le (h : Slice ℓ V I a) :
    perimeter (active V I a) ≤ 2*((V.axis true).card + (V.axis false).card) + I.card*ℓ :=
  (card_le_card boundary_subset).trans (h.cover_card _ _)

end
end Paper.ContourShape
