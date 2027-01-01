import Paper.DepthGeometrySchedule

/-!
# Terminal wires and causal separation for the incidence cut
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


/-- A side of a rectangle, with the normal coordinate and choice of end. -/
structure Face where
  normal : Bool
  high : Bool
  deriving DecidableEq

/-- One incidence of an occupied boundary cell with an artificial side. -/
structure Incidence where
  face : Face
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def Face.artificial (f : Face) (L : ℕ) (V : Box) : Prop :=
  if f.high then V.hi f.normal + 1 < L else 0 < V.lo f.normal

def Face.depth (f : Face) (V : Box) (p : Point) : ℕ :=
  if f.high then V.hi f.normal - coord f.normal p
  else coord f.normal p - V.lo f.normal

def Incidence.contains (i : Incidence) (p : Point) (r : ℕ) : Prop :=
  i.lo ≤ coord (!i.face.normal) p + r ∧ coord (!i.face.normal) p ≤ i.hi + r

def Incidence.omits (i : Incidence) (V : Box) (a : Bool → ℕ) (p : Point) : Prop :=
  i.face.depth V p < a i.face.normal ∧ i.contains p (a (!i.face.normal))

/-- Geometric region at a slice with `a b` remaining steps along axis `b`. -/
def active (V : Box) (I : Finset Incidence) (a : Bool → ℕ) : Finset Point := by
  classical
  exact V.sites.filter fun p => ∀ i ∈ I, ¬ i.omits V a p

/-- The cut must include incidences from every cell meeting the allowed
outputs on an artificial side. -/
def Covers (L ℓ : ℕ) (V : Box) (A : Finset Point) (I : Finset Incidence) : Prop :=
  ∀ x ∈ A, ∀ f : Face, f.artificial L V → f.depth V x < ℓ →
    ∃ i ∈ I, i.face = f ∧ i.contains x 0

variable {L ℓ : ℕ} {V : Box} {A : Finset Point} {I : Finset Incidence}
  {a a' : Bool → ℕ} {p q x y : Point} {f : Face} {i : Incidence} {m : Fin 4}

theorem mem_active :
    p ∈ active V I a ↔ p ∈ V.sites ∧ ∀ i ∈ I, ¬ i.omits V a p := by
  classical
  simp only [active, mem_filter]

theorem active_subset (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :
    active V I a ⊆ V.sites := fun _ hp => (mem_active.mp hp).1

@[simp] theorem active_zero (V : Box) (I : Finset Incidence) :
    active V I 0 = V.sites := by
  ext p
  simp [mem_active, Incidence.omits]

theorem Face.depth_le (f : Face) (V : Box) (p q : Point) :
    f.depth V p ≤ f.depth V q + Nat.dist (coord f.normal p) (coord f.normal q) := by
  unfold depth Nat.dist
  split <;> omega

theorem Incidence.contains_of_reach {r : ℕ} (hi : i.contains q r)
    (h : Reach a p q) : i.contains p (r + a (!i.face.normal)) := by
  have hh := h (!i.face.normal)
  unfold Nat.dist at hh
  unfold contains at *
  omega

theorem Incidence.omits_of_reach (hi : i.omits V a q) (h : Reach a' p q) :
    i.omits V (a + a') p := by
  have hh := (i.face.depth_le V p q).trans (Nat.add_le_add_left (h i.face.normal) _)
  exact ⟨hh.trans_lt (Nat.add_lt_add_right hi.1 _), Incidence.contains_of_reach hi.2 h⟩

theorem active_forward (hp : p ∈ active V I (a + step m))
    (hq : q ∈ V.sites) (h : Reach (step m) p q) :
    q ∈ active V I a := by
  refine mem_active.mpr ⟨hq, fun i hi ho => ?_⟩
  exact (mem_active.mp hp).2 i hi (Incidence.omits_of_reach ho h)

theorem active_mono (hle : ∀ b, a b ≤ a' b) : active V I a' ⊆ active V I a := by
  intro p hp
  refine mem_active.mpr ⟨(mem_active.mp hp).1, fun i hi ho => ?_⟩
  apply (mem_active.mp hp).2 i hi
  refine ⟨ho.1.trans_le (hle _), ?_⟩
  obtain ⟨hl,hr⟩ := ho.2
  exact ⟨hl.trans (Nat.add_le_add_left (hle _) _),hr.trans (Nat.add_le_add_left (hle _) _)⟩



theorem exit_face (hp : p ∈ V.sites) (hy : y ∈ grid L)
    (hout : y ∉ V.sites) (h : Reach a p y) :
    ∃ f : Face, f.artificial L V ∧ f.depth V p < a f.normal := by
  rw [Box.mem_sites] at hout
  push_neg at hout
  obtain ⟨b,hb⟩ := hout
  have h₁ := Box.mem_axis.mp (Box.mem_sites.mp hp b)
  have h₂ := coord_lt b hy
  have h₃ := h b
  unfold Nat.dist at h₃
  rw [Box.mem_axis] at hb
  by_cases hh : coord b y < V.lo b
  · refine ⟨⟨b,false⟩, ?_⟩
    simp only [Face.artificial, Face.depth, Bool.false_eq_true, ↓reduceIte]
    omega
  · refine ⟨⟨b,true⟩, ?_⟩
    simp only [Face.artificial, Face.depth, ↓reduceIte]
    omega

theorem side_reach (hs : side p q) (b : Bool) :
    Nat.dist (coord b p) (coord b q) ≤ 1 := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,_⟩ := hs
  cases b <;> simp [coord,Nat.dist] <;> omega

theorem side_same_axis (hs : side p q) (b : Bool) :
    coord b p = coord b q ∨ coord (!b) p = coord (!b) q := by
  cases b
  · exact hs.2.symm
  · exact hs.2


/-- No retained gate reaches both an allowed output and a site outside the
rectangle. `Reach` also permits paths that leave and reenter the rectangle. -/
theorem active_separation (hcover : Covers L ℓ V A I)
    (hw : ∀ b, 2*a b + 1 < ℓ) (hp : p ∈ active V I a) (hq : q ∈ active V I a)
    (hs : side p q) (hx : x ∈ A) (hy : y ∈ grid L) (hout : y ∉ V.sites)
    (hpx : Reach a p x) (hqy : Reach a q y) : False := by
  obtain ⟨f,hf,hdepth⟩ := exit_face (mem_active.mp hq).1 hy hout hqy
  have dx : f.depth V x < ℓ := by
    have h₁ := (f.depth_le V x p).trans
      (Nat.add_le_add_left (hpx.symm f.normal) _)
    have h₂ := (f.depth_le V p q).trans
      (Nat.add_le_add_left (side_reach hs f.normal) _)
    have := hw f.normal
    omega
  obtain ⟨i,hi,hif,hix⟩ := hcover x hx f hf dx
  subst f
  have hip := Incidence.contains_of_reach hix hpx
  rw [zero_add] at hip
  rcases side_same_axis hs i.face.normal with hn | ht
  · apply (mem_active.mp hp).2 i hi
    exact ⟨by simpa only [Face.depth,hn] using hdepth, hip⟩
  · apply (mem_active.mp hq).2 i hi
    exact ⟨hdepth, by simpa only [Incidence.contains,ht] using hip⟩


end

end Paper.DepthGeometry
