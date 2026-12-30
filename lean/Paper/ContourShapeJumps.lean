import Paper.ContourShapeProfile

/-!
# Separation of changes of height

A change on one side can occur only at an endpoint of one of the
enlarged intervals. We need no prior choice of a merger of intervals.
A jump has constant profiles on both sides, all the way through a
128-cell neighbourhood, and cannot be close to a corner.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Finset Paper.DepthGeometry
noncomputable section

def Jump (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (j : ℤ) : Prop :=
  foot V (!f.normal) < j ∧ j < top V (!f.normal) ∧
    ¬(cut I a f (j-1) ↔ cut I a f j)

def leftMark (a : Bool → ℕ) (i : Incidence) : Face × ℤ :=
  (i.face,(i.lo : ℤ) - depth a (!i.face.normal))

def rightMark (a : Bool → ℕ) (i : Incidence) : Face × ℤ :=
  (i.face,(i.hi : ℤ) + 1 + depth a (!i.face.normal))

def marks (I : Finset Incidence) (a : Bool → ℕ) :=
  I.image (leftMark a) ∪ I.image (rightMark a)

theorem marks_card (I : Finset Incidence) (a : Bool → ℕ) :
    (marks I a).card ≤ 2*I.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {j s t : ℤ} {i : Incidence}

theorem Jump.split (hj : Jump V I a f j) :
    (¬ cut I a f (j-1) ∧ cut I a f j) ∨
    (cut I a f (j-1) ∧ ¬ cut I a f j) := by
  have := hj.2.2
  tauto

theorem Jump.endpoint (hj : Jump V I a f j) :
    ∃ i ∈ I, i.face = f ∧
      ((¬ cut I a f (j-1) ∧ j = i.lo - depth a (!f.normal)) ∨
       (¬ cut I a f j ∧ j = i.hi + 1 + depth a (!f.normal))) := by
  rcases hj.split with ⟨hn,i,hi,he,hm⟩ | ⟨⟨i,hi,he,hm⟩,hn⟩
  · have hn' : ¬along i a (j-1) := fun h => hn ⟨i,hi,he,h⟩
    refine ⟨i,hi,he,Or.inl ⟨hn,?_⟩⟩
    simp only [along,he] at hm hn'
    omega
  · have hn' : ¬along i a j := fun h => hn ⟨i,hi,he,h⟩
    refine ⟨i,hi,he,Or.inr ⟨hn,?_⟩⟩
    simp only [along,he] at hm hn'
    omega

theorem Jump.mem (hj : Jump V I a f j) : (f,j) ∈ marks I a := by
  obtain ⟨i,hi,rfl,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ := hj.endpoint
  · exact mem_union_left _ (mem_image_of_mem (leftMark a) hi)
  · exact mem_union_right _ (mem_image_of_mem (rightMark a) hi)

theorem Jump.margin (hj : Jump V I a f j) (h : Slice ℓ V I a) :
    foot V (!f.normal) + depth a (!f.normal) + 128 ≤ j ∧
    j + depth a (!f.normal) + 128 ≤ top V (!f.normal) := by
  obtain ⟨i,hi,rfl,hr⟩ := hj.endpoint
  obtain ⟨hl,hu,_⟩ := hj
  obtain ⟨h₁,h₂⟩ := h.inside i hi
  have h₃ := h.length i hi
  have h₄ := h.leftGap i hi
  have h₅ := h.rightGap i hi
  have h₆ := h.deep (!i.face.normal)
  simp only [foot,top,depth] at hl hu hr ⊢
  omega

/-- Near a jump the profile is a single step function. -/
theorem Jump.local_cut (hj : Jump V I a f j) (h : Slice ℓ V I a)
    (ht : j - 128 ≤ t ∧ t < j + 128) :
    cut I a f t ↔ if t < j then cut I a f (j-1) else cut I a f j := by
  obtain ⟨i,hi,rfl,hr⟩ := hj.endpoint
  have hw := h.deep (!i.face.normal)
  have hl := h.length i hi
  rcases hr with ⟨hn,he⟩ | ⟨hn,he⟩
  · unfold depth at he
    have hc : ∀ s, j ≤ s → s < j+128 → cut I a i.face s := by
      intro s _ _
      exact ⟨i,hi,rfl,by unfold along depth; omega⟩
    split
    · refine ⟨?_, fun h' => (hn h').elim⟩
      rintro ⟨u,hu,hf,hm⟩
      have hnu : ¬along u a (j-1) := fun hc => hn ⟨u,hu,hf,hc⟩
      have hs := h.separation u hu i hi hf
      simp only [along,depth,hf] at hm hnu
      omega
    · exact iff_of_true (hc t (by omega) ht.2) (hc j le_rfl (by omega))
  · unfold depth at he
    have hc : ∀ s, j-128 ≤ s → s < j → cut I a i.face s := by
      intro s _ _
      exact ⟨i,hi,rfl,by unfold along depth; omega⟩
    split
    · exact iff_of_true (hc t ht.1 (by omega)) (hc (j-1) (by omega) (by omega))
    · refine ⟨?_, fun h' => (hn h').elim⟩
      rintro ⟨u,hu,hf,hm⟩
      have hnu : ¬along u a j := fun hc => hn ⟨u,hu,hf,hc⟩
      have hs := h.separation i hi u hu hf.symm
      simp only [along,depth,hf] at hm hnu
      omega

theorem Jump.separation {j' : ℤ} (hj : Jump V I a f j) (hj' : Jump V I a f j')
    (h : Slice ℓ V I a) (hjj' : j < j') : j + 128 ≤ j' := by
  by_contra hn
  apply hj'.2.2
  rw [hj.local_cut h (t:=j'-1) (by omega),hj.local_cut h (t:=j') (by omega),
    if_neg (show ¬ j'-1 < j by omega),if_neg (show ¬ j' < j by omega)]

theorem level_chain (hst : s ≤ t)
    (hl : foot V (!f.normal) ≤ s) (hr : t < top V (!f.normal))
    (hn : ∀ j, s < j → j ≤ t → ¬Jump V I a f j) :
    level V I a f s = level V I a f t := by
  suffices aux : ∀ n : ℤ, s ≤ n → n ≤ t → level V I a f s = level V I a f n from
    aux t hst le_rfl
  intro n hsn
  refine Int.le_induction (P:=fun q => q ≤ t → level V I a f s = level V I a f q)
    (fun _ => rfl) ?_ n hsn
  intro q hsq ih hqt
  refine (ih (by omega)).trans (level_eq ?_)
  by_contra h
  exact hn (q+1) (by omega) hqt ⟨by omega,by omega,by simpa using h⟩

theorem level_constant
    (hl : foot V (!f.normal) ≤ min s t) (hr : max s t < top V (!f.normal))
    (hn : ∀ j, min s t < j → j ≤ max s t → ¬Jump V I a f j) :
    level V I a f s = level V I a f t := by
  have h := level_chain (min_le_max (a:=s) (b:=t)) hl hr hn
  rcases le_total s t with h' | h'
  · rwa [min_eq_left h',max_eq_right h'] at h
  · rw [min_eq_right h',max_eq_left h'] at h
    exact h.symm

def anchor (V : Box) (f : Face) :=
  if f.high then top V f.normal - 1 else foot V f.normal

def Collar (V : Box) (a : Bool → ℕ) (f : Face) (z : ℤ) : Prop :=
  foot V f.normal ≤ z ∧ z < top V f.normal ∧
    (if f.high then top V f.normal ≤ z + depth a f.normal + 128
     else z < foot V f.normal + depth a f.normal + 128)

/-- Endpoints of a side, translated by the two neighbouring sides. -/
def endpoint (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (e : Bool) :=
  level V I a ⟨!f.normal,e⟩ (anchor V f)

theorem Slice.corner_level (h : Slice ℓ V I a) (hc : Collar V a f s) (e : Bool) :
    level V I a ⟨!f.normal,e⟩ s = endpoint V I a f e := by
  have hw := h.room f.normal
  have hd := depth_nonneg a f.normal
  unfold Collar at hc
  apply level_constant
  · simp only [Bool.not_not,anchor]
    split <;> omega
  · simp only [Bool.not_not,anchor]
    split <;> omega
  · intro j hj hj' hh
    have hm := hh.margin h
    simp only [Bool.not_not,anchor] at hm hj hj'
    split at hc <;> split at hj <;> split at hj' <;> first | contradiction | omega

theorem Slice.corner_band (h : Slice ℓ V I a) (hc : Collar V a f s) :
    band V I a (!f.normal) s t ↔
      endpoint V I a f false ≤ t ∧ t < endpoint V I a f true := by
  unfold band
  rw [h.corner_level hc,h.corner_level hc]

end
end Paper.ContourShape
