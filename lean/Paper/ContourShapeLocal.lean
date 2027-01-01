import Paper.ContourShapeBoundary

/-!
# Long faces and connectors near a short contour

For a long face we exclude translated corner endpoints and the jumps
of its own profile. For a connector we exclude the two ends of the
connector. Either condition gives a full half-plane neighbourhood,
including all cells touching a vertex at distance exactly `k`.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Paper.DepthGeometry Paper.ContourSplit
noncomputable section

variable {ℓ k : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {b e : Bool} {z j s t r d : ℤ}

/-- Clearance from the two translated corners and from all changes of this side. -/
def Clear (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ)
    (k : ℕ) : Prop :=
  endpoint V I a f false + k < t ∧ t + k < endpoint V I a f true ∧
    ∀ j : ℤ, Jump V I a f j → ¬ (t - k ≤ j ∧ j ≤ t + k)

theorem Clear.range (h : Clear V I a f t k) (hs : BoxNear k t s) :
    endpoint V I a f false ≤ s ∧ s < endpoint V I a f true := by
  unfold BoxNear at hs
  obtain ⟨hl,hu,_⟩ := h
  omega

theorem Clear.level_eq (h : Clear V I a f t k) (hs : BoxNear k t s) :
    level V I a f t = level V I a f s := by
  have h₁ := h.range hs
  have h₂ := h.range (s:=t) (by unfold BoxNear; omega)
  have h₃ : foot V (!f.normal) ≤ endpoint V I a f false := (lower_bounds V I a _ _).1
  have h₄ : endpoint V I a f true ≤ top V (!f.normal) := (upper_bounds V I a _ _).2
  refine level_constant (by omega) (by omega) ?_
  intro j _ _ hj
  exact h.2.2 j hj (by unfold BoxNear at hs; omega)

theorem Clear.cap_eq (h : Clear V I a f t k) (hs : BoxNear k t s) :
    cap V I a f t = level V I a f s := by
  have hm := h.level_eq (s:=t-1) (by unfold BoxNear; omega)
  simp only [cap,←hm,min_self,max_self,ite_self]
  exact h.level_eq hs

theorem Slice.band_face (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hr : BoxNear k (level V I a f s) r) :
    band V I a f.normal s r ↔
      if f.high then r < level V I a f s else level V I a f s ≤ r := by
  have hw := h.room f.normal
  have hl := lower_bounds V I a f.normal s
  have hu := upper_bounds V I a f.normal s
  cases f with
  | mk b e =>
    cases e <;> simp only [band,BoxNear,Bool.false_eq_true,↓reduceIte] at hr hw hl hu ⊢ <;>
      omega

theorem near_collar (hk : k ≤ 56) (hr : BoxNear k (level V I a f s) r)
    (hb : band V I a f.normal s r) : Collar V a f r := by
  have hl := lower_bounds V I a f.normal s
  have hu := upper_bounds V I a f.normal s
  refine ⟨hb.outer.1,hb.outer.2,?_⟩
  cases f with
  | mk b e =>
    cases e <;> simp only [BoxNear,Bool.false_eq_true,↓reduceIte] at hr hl hu ⊢ <;>
      omega

theorem Slice.face_plane (h : Slice ℓ V I a) (hk : k ≤ 56) (hc : Clear V I a f t k) :
    Plane (active V I a) f.normal (cap V I a f t) t k := by
  refine ⟨f.high,?_⟩
  intro r s hr hs
  rw [hc.cap_eq hs] at hr ⊢
  rw [line_cell,←h.band_face hk hr]
  exact ⟨And.left,fun hb => ⟨hb,(h.corner_band (near_collar hk hr hb)).mpr (hc.range hs)⟩⟩

theorem deep_strip (hd : (k:ℤ) < d ∧ d + k < depth a f.normal)
    (hs : BoxNear k (place V f d) s) : strip V a f s := by
  unfold BoxNear place at hs
  unfold strip
  by_cases he : f.high = true <;> simp only [he,Bool.false_eq_true,↓reduceIte] at hs ⊢ <;> omega

theorem Slice.band_strip (h : Slice ℓ V I a) (hs : strip V a f s) :
    band V I a f.normal r s ↔ ¬cut I a f r := by
  have hw := h.room f.normal
  have hl := lower_bounds V I a f.normal r
  have hu := upper_bounds V I a f.normal r
  constructor
  · intro hb hc
    have he : level V I a f r = place V f (depth a f.normal) := by
      simp only [level,offset,if_pos hc]
    cases f with
    | mk b e =>
      cases e <;>
        simp only [band,strip,place,Bool.false_eq_true,↓reduceIte] at hs hb he <;> omega
  · intro hn
    have he : level V I a f r = place V f 0 := by
      simp only [level,offset,if_neg hn]
    cases f with
    | mk b e =>
      cases e <;>
        simp only [band,strip,place,Bool.false_eq_true,↓reduceIte] at hs hw hl hu he ⊢ <;>
        omega

theorem Jump.side (hj : Jump V I a f j) (h : Slice ℓ V I a)
    (hr : j - 128 ≤ r ∧ r < j + 128) :
    ¬cut I a f r ↔ if rise I a f j then r < j else j ≤ r := by
  classical
  rw [hj.local_cut h hr]
  rcases hj.split with ⟨hn,hc⟩ | ⟨hc,hn⟩
  · simp [rise,hn,hc]
  · simp [rise,hn,hc]

theorem Slice.jump_plane (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hj : Jump V I a f j) (hd : (k:ℤ) < d ∧ d + k < depth a f.normal) :
    Plane (active V I a) (!f.normal) j (place V f d) k := by
  refine ⟨rise I a f j,?_⟩
  intro r s hr hs
  have hm := hj.margin h
  have hb : band V I a (!f.normal) s r :=
    band.inner (by unfold BoxNear at hr; omega)
  rw [line_cell,Bool.not_not,h.band_strip (deep_strip hd hs),and_iff_right hb]
  exact hj.side h (by unfold BoxNear at hr; omega)

theorem Slice.face_flat (h : Slice ℓ V I a) (hk : k ≤ 56) (hc : Clear V I a f t k) :
    Flat (active V I a) k (faceRay V I a f t).1 :=
  ⟨_,_,_,rfl,h.face_plane hk hc⟩

theorem Slice.jump_flat (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hj : Jump V I a f j) (hd : (k:ℤ) < d ∧ d + k < depth a f.normal) :
    Flat (active V I a) k (jumpRay V I a f j d).1 :=
  ⟨_,_,_,rfl,h.jump_plane hk hj hd⟩

end
end Paper.ContourShape
