import Paper.ContourShapeConnected
import Paper.ContourShapeChart

/-!
# Side profiles for an indented rectangle

The four cell inequalities are half-open, with integer coordinates of
the dual vertices as endpoints. In particular a failing inequality
exhibits a half-line from a missing cell all the way to the exterior.
-/

set_option autoImplicit false

namespace Paper.ContourShape

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point coord)

noncomputable section

def axis (b : Bool) (v : Vertex) := if b then v.1 else v.2

def line (b : Bool) (z t : ℤ) : Vertex := if b then (z,t) else (t,z)

@[simp] theorem axis_line (b : Bool) (z t : ℤ) : axis b (line b z t) = z := by
  cases b <;> rfl

@[simp] theorem axis_other (b : Bool) (z t : ℤ) : axis (!b) (line b z t) = t := by
  cases b <;> rfl

@[simp] theorem line_axis (b : Bool) (v : Vertex) :
    line b (axis b v) (axis (!b) v) = v := by cases b <;> rfl

theorem swap (b : Bool) (z t : ℤ) : line b z t = line (!b) t z := by cases b <;> rfl

def foot (V : Box) (b : Bool) : ℤ := V.lo b

def top (V : Box) (b : Bool) : ℤ := (V.hi b : ℤ) + 1

def depth (a : Bool → ℕ) (b : Bool) : ℤ := a b

def along (i : Incidence) (a : Bool → ℕ) (t : ℤ) : Prop :=
  (i.lo : ℤ) - depth a (!i.face.normal) ≤ t ∧
  t < (i.hi : ℤ) + 1 + depth a (!i.face.normal)

def cut (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) : Prop :=
  ∃ i ∈ I, i.face = f ∧ along i a t

open scoped Classical in
def offset (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) : ℤ :=
  if cut I a f t then depth a f.normal else 0

/-- The vertex coordinate at depth `d`, measured from the indicated end. -/
def place (V : Box) (f : Face) (d : ℤ) : ℤ :=
  if f.high then top V f.normal - d else foot V f.normal + d

def level (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) : ℤ :=
  place V f (offset I a f t)

def band (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (b : Bool) (t z : ℤ) : Prop :=
  level V I a ⟨b,false⟩ t ≤ z ∧ z < level V I a ⟨b,true⟩ t

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {v : Vertex} {b : Bool} {s t z : ℤ}

theorem depth_nonneg (a : Bool → ℕ) (b : Bool) : 0 ≤ depth a b := Int.ofNat_nonneg _

theorem Slice.room (h : Slice ℓ V I a) (b : Bool) :
    foot V b + 2*depth a b + 128 ≤ top V b := by
  have := h.span b
  unfold foot depth top
  omega

theorem offset_bounds (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) :
    0 ≤ offset I a f t ∧ offset I a f t ≤ depth a f.normal := by
  have := depth_nonneg a f.normal
  unfold offset
  split <;> omega

theorem lower_bounds (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (b : Bool) (t : ℤ) :
    foot V b ≤ level V I a ⟨b,false⟩ t ∧
      level V I a ⟨b,false⟩ t ≤ foot V b + depth a b := by
  have := offset_bounds I a ⟨b,false⟩ t
  simp only [level, place, Bool.false_eq_true, ↓reduceIte] at this ⊢
  omega

theorem upper_bounds (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (b : Bool) (t : ℤ) :
    top V b - depth a b ≤ level V I a ⟨b,true⟩ t ∧
      level V I a ⟨b,true⟩ t ≤ top V b := by
  have := offset_bounds I a ⟨b,true⟩ t
  simp only [level, place, ↓reduceIte] at this ⊢
  omega

theorem band.outer (h : band V I a b t z) : foot V b ≤ z ∧ z < top V b :=
  ⟨(lower_bounds V I a b t).1.trans h.1, h.2.trans_le (upper_bounds V I a b t).2⟩

theorem band.inner (hz : foot V b + depth a b ≤ z ∧ z < top V b - depth a b) :
    band V I a b t z :=
  ⟨(lower_bounds V I a b t).2.trans hz.1, hz.2.trans_le (upper_bounds V I a b t).1⟩

theorem level_eq (h : cut I a f t ↔ cut I a f s) :
    level V I a f t = level V I a f s := by
  by_cases hc : cut I a f t
  · simp only [level,offset,if_pos hc,if_pos (h.mp hc)]
  · simp only [level,offset,if_neg hc,if_neg (mt h.mpr hc)]

def natPoint (v : Vertex) : Point := (v.1.toNat,v.2.toNat)

theorem nat_axis (b : Bool) (h : 0 ≤ v.1 ∧ 0 ≤ v.2) :
    (coord b (natPoint v) : ℤ) = axis b v := by
  cases b <;> simp [coord,natPoint,axis,h.1,h.2]

theorem mem_to_band {p : Point} (hp : p ∈ active V I a) (b : Bool) :
    band V I a b (coord (!b) p) (coord b p) := by
  obtain ⟨hs,ho⟩ := mem_active.mp hp
  obtain ⟨hl,hu⟩ := Box.mem_axis.mp (Box.mem_sites.mp hs b)
  have aux (h : Bool) : offset I a ⟨b,h⟩ (coord (!b) p) ≤
      (if h then (V.hi b : ℤ) - coord b p else (coord b p : ℤ) - V.lo b) := by
    unfold offset
    split
    · rename_i hc
      obtain ⟨i,hi,he,hm⟩ := hc
      have hn := ho i hi
      simp only [Incidence.omits,Face.depth,Incidence.contains,along,depth,he] at hm hn ⊢
      cases h <;> simp only [Bool.false_eq_true,↓reduceIte] at hn ⊢ <;> omega
    · split <;> omega
  have h₁ := aux false
  have h₂ := aux true
  simp only [band,level,place,foot,top,Bool.false_eq_true,↓reduceIte] at h₁ h₂ ⊢
  omega

theorem mem_of_band {p : Point}
    (hp : ∀ b, band V I a b (coord (!b) p) (coord b p)) : p ∈ active V I a := by
  refine mem_active.mpr ⟨Box.mem_sites.mpr ?_, ?_⟩
  · intro b
    have := (hp b).outer
    unfold foot top at this
    rw [Box.mem_axis]
    omega
  · intro i hi ho
    obtain ⟨hd,hc⟩ := ho
    have hb := hp i.face.normal
    have ht : cut I a i.face (coord (!i.face.normal) p) := by
      refine ⟨i,hi,rfl,?_⟩
      unfold Incidence.contains at hc
      unfold along depth
      omega
    have he : offset I a i.face (coord (!i.face.normal) p) = depth a i.face.normal :=
      if_pos ht
    cases hi' : i.face with
    | mk b k =>
      cases k <;> simp only [hi',band,level,place,foot,top,depth,Face.depth,
      Bool.false_eq_true,↓reduceIte] at hd hb he <;> omega

theorem cell_iff :
    cell (active V I a) v ↔ ∀ b, band V I a b (axis (!b) v) (axis b v) := by
  constructor
  · rintro ⟨hx,hy,hp⟩ b
    rw [←nat_axis _ ⟨hx,hy⟩,←nat_axis _ ⟨hx,hy⟩]
    exact mem_to_band hp b
  · intro h
    have hn : 0 ≤ v.1 ∧ 0 ≤ v.2 := by
      have hx := (h true).outer.1
      have hy := (h false).outer.1
      simp only [axis,foot,Bool.false_eq_true,↓reduceIte] at hx hy
      omega
    refine ⟨hn.1,hn.2,mem_of_band (p:=natPoint v) ?_⟩
    intro b
    rw [nat_axis _ hn,nat_axis _ hn]
    exact h b

theorem line_cell :
    cell (active V I a) (line b z t) ↔ band V I a b t z ∧ band V I a (!b) z t := by
  rw [cell_iff]
  constructor
  · intro h
    exact ⟨by simpa only [axis_other,axis_line] using h b,
      by simpa only [Bool.not_not,axis_line,axis_other] using h (!b)⟩
  · rintro ⟨h₁,h₂⟩ c
    cases b <;> cases c <;> first | exact h₁ | exact h₂

/-- Every missing cell has a horizontal or vertical ray of missing cells
to infinity. Thus no complement component is a bounded hole. -/
theorem no_holes (h : ¬cell (active V I a) v) :
    ∃ b : Bool, (∀ n : ℕ, ¬cell (active V I a) (line b (axis b v - n) (axis (!b) v))) ∨
      (∀ n : ℕ, ¬cell (active V I a) (line b (axis b v + n) (axis (!b) v))) := by
  rw [cell_iff] at h
  obtain ⟨b,hb⟩ := not_forall.mp h
  refine ⟨b,?_⟩
  unfold band at hb
  by_cases he : axis b v < level V I a ⟨b,false⟩ (axis (!b) v)
  · left
    intro n hc
    have := (line_cell.mp hc).1.1
    omega
  · right
    intro n hc
    have := (line_cell.mp hc).1.2
    omega

end
end Paper.ContourShape
