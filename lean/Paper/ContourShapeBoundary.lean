import Paper.ContourShapeJumps
import Paper.ContourShapePlane

/-!
# Boundary edges and directed starts

A missing neighbour either crosses a side profile, or crosses a change
in a perpendicular profile. A directed start on a long side is located
at the deeper of the two adjacent levels. Starts on a connector are
indexed by depths from 1 through the depth of the indentation.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Paper.DepthGeometry Paper.ContourSplit
noncomputable section

open scoped Classical in
def rise (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (j : ℤ) :=
  decide (cut I a f j)

def strip (V : Box) (a : Bool → ℕ) (f : Face) (t : ℤ) : Prop :=
  if f.high then top V f.normal - depth a f.normal ≤ t ∧ t < top V f.normal
  else foot V f.normal ≤ t ∧ t < foot V f.normal + depth a f.normal

def vertexDepth (V : Box) (f : Face) (t : ℤ) :=
  if f.high then top V f.normal - t else t - foot V f.normal

def cap (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) :=
  if f.high then min (level V I a f t) (level V I a f (t-1))
  else max (level V I a f t) (level V I a f (t-1))

def faceRay (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) :=
  ray f.normal f.high (cap V I a f t) t

def jumpRay (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (j d : ℤ) :=
  ray (!f.normal) (rise I a f j) j (place V f d)

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {b e : Bool} {z j s t d : ℤ}

@[simp] theorem place_depth (V : Box) (f : Face) (t : ℤ) :
    place V f (vertexDepth V f t) = t := by
  unfold place vertexDepth
  split <;> omega

theorem offset_change {r : ℤ}
    (ho : offset I a f r < offset I a f s) :
    ¬cut I a f r ∧ cut I a f s := by
  have := depth_nonneg a f.normal
  unfold offset at ho
  split at ho <;> split at ho <;> first | omega | exact ⟨by assumption,by assumption⟩

theorem change_jump (hl : foot V (!f.normal) < j) (hr : j < top V (!f.normal))
    (ho : offset I a f (inward e j) < offset I a f (inward (!e) j)) :
    Jump V I a f j ∧ e = rise I a f j := by
  classical
  obtain ⟨hn,hc⟩ := offset_change ho
  cases e <;> simp only [inward,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] at hn hc
  · exact ⟨⟨hl,hr,fun h => hn (h.mp hc)⟩, (decide_eq_false hn).symm⟩
  · exact ⟨⟨hl,hr,fun h => hn (h.mpr hc)⟩, (decide_eq_true hc).symm⟩

theorem change_perp
    (hl : foot V b < z) (hr : z < top V b)
    (hi : band V I a (!b) (inward e z) t)
    (ho : ¬band V I a (!b) (inward (!e) z) t) :
    ∃ m : Bool, Jump V I a ⟨!b,m⟩ z ∧ e = rise I a ⟨!b,m⟩ z ∧ strip V a ⟨!b,m⟩ t := by
  have hout := hi.outer
  unfold band at hi ho
  by_cases he : t < level V I a ⟨!b,false⟩ (inward (!e) z)
  · have hc : offset I a ⟨!b,false⟩ (inward e z) <
        offset I a ⟨!b,false⟩ (inward (!e) z) := by
      simp only [level,place,Bool.false_eq_true,↓reduceIte] at hi he
      omega
    have hm := change_jump (V:=V) (by simpa using hl) (by simpa using hr) hc
    refine ⟨false,hm.1,hm.2,hout.1,?_⟩
    exact he.trans_le (lower_bounds V I a _ _).2

  · have he' : level V I a ⟨!b,true⟩ (inward (!e) z) ≤ t := by omega
    have hc : offset I a ⟨!b,true⟩ (inward e z) <
        offset I a ⟨!b,true⟩ (inward (!e) z) := by
      simp only [level,place,↓reduceIte] at hi he'
      omega
    have hm := change_jump (V:=V) (by simpa using hl) (by simpa using hr) hc
    refine ⟨true,hm.1,hm.2,?_,hout.2⟩
    exact (upper_bounds V I a _ _).1.trans he'

theorem Cross.kind (hc : Cross (active V I a) b e z t) :
    z = level V I a ⟨b,e⟩ t ∨
    ∃ m : Bool, Jump V I a ⟨!b,m⟩ z ∧ e = rise I a ⟨!b,m⟩ z ∧ strip V a ⟨!b,m⟩ t := by
  obtain ⟨hn,ht⟩ := line_cell.mp hc.1
  by_cases he : band V I a b t (inward (!e) z)
  · have ho : ¬band V I a (!b) (inward (!e) z) t :=
      fun h => hc.2 (line_cell.mpr ⟨he,h⟩)
    have h₁ := hn.outer
    have h₂ := he.outer
    right
    refine change_perp ?_ ?_ ht ho <;>
      cases e <;> simp only [inward,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte] at h₁ h₂ <;> omega
  · left
    cases e <;> simp only [band,inward,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] at he hn <;> omega

theorem cap_of_level
    (h₁ : band V I a b t (inward e z))
    (h₂ : band V I a b (t-1) (inward e z))
    (hs : s = t ∨ s = t-1) (hz : z = level V I a ⟨b,e⟩ s) :
    z = cap V I a ⟨b,e⟩ t := by
  rcases hs with rfl | rfl <;> cases e <;>
    simp only [cap,band,inward,Bool.false_eq_true,↓reduceIte] at h₁ h₂ ⊢ <;> omega

theorem collar_of_level (hz : z = level V I a ⟨b,e⟩ s)
    (ho : foot V b ≤ inward e z ∧ inward e z < top V b) :
    Collar V a ⟨b,e⟩ (inward e z) := by
  refine ⟨ho.1,ho.2,?_⟩
  cases e
  · have := lower_bounds V I a b s
    simp only [inward,Bool.false_eq_true,↓reduceIte]
    omega
  · have := upper_bounds V I a b s
    simp only [inward,↓reduceIte]
    omega

theorem depth_of_strip (h₁ : foot V f.normal ≤ t-1) (h₂ : t < top V f.normal)
    (hs : s = t ∨ s = t-1) (hm : strip V a f s) :
    1 ≤ vertexDepth V f t ∧ vertexDepth V f t ≤ depth a f.normal := by
  unfold strip at hm
  unfold vertexDepth
  split at hm <;> split <;> first | contradiction | omega

def SideRange (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) : Prop :=
  endpoint V I a f false < t ∧ t < endpoint V I a f true

theorem SideRange.bounds (h : SideRange V I a f t) :
    foot V (!f.normal) < t ∧ t < top V (!f.normal) :=
  ⟨(lower_bounds V I a _ _).1.trans_lt h.1, h.2.trans_le (upper_bounds V I a _ _).2⟩

theorem Slice.arm_cases (h : Slice ℓ V I a) {u x : Vertex}
    (ha : Arm (active V I a) (u,x)) :
    (∃ f t, SideRange V I a f t ∧ (u,x) = faceRay V I a f t) ∨
    (∃ f j d, Jump V I a f j ∧ 1 ≤ d ∧ d ≤ depth a f.normal ∧
      (u,x) = jumpRay V I a f j d) := by
  obtain ⟨b,e,z,t,he⟩ := ha.ray_cases
  rw [he,ray_arm] at ha
  obtain ⟨h₁,h₂,hc⟩ := ha
  obtain ⟨hn,ht⟩ := line_cell.mp h₁
  obtain ⟨hn',ht'⟩ := line_cell.mp h₂
  obtain ⟨s,hs,hcross⟩ : ∃ s, (s = t ∨ s = t-1) ∧ Cross (active V I a) b e z s := by
    rcases hc with h' | h'
    · exact ⟨t,Or.inl rfl,h'⟩
    · exact ⟨t-1,Or.inr rfl,h'⟩

  rw [he]
  rcases hcross.kind with hz | ⟨m,hj,hm,hstrip⟩
  · left
    have hcap := cap_of_level hn hn' hs hz
    have hc := collar_of_level hz hn.outer
    have hl := ((h.corner_band hc (t:=t-1)).mp ht').1
    have hu := ((h.corner_band hc (t:=t)).mp ht).2
    refine ⟨⟨b,e⟩,t,⟨by omega,hu⟩,?_⟩
    exact congrArg (fun y => ray b e y t) hcap
  · right
    have hd := depth_of_strip ht'.outer.1 ht.outer.2 hs hstrip
    refine ⟨⟨!b,m⟩,z,_,hj,hd.1,hd.2,?_⟩
    simp only [jumpRay,Bool.not_not,place_depth,hm]

end
end Paper.ContourShape
