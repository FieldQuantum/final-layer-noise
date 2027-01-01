import Paper.ContourShapeDefs

/-!
# Connectivity of a slice

Inside each outer collar the perpendicular omissions are constant along
the collar's depth. Project one coordinate to the nearest point in the
inner rectangle, then the other, and move freely within that rectangle.
-/

set_option autoImplicit false

namespace Paper.ContourShape

open Finset FinalLayer Paper.DepthGeometry

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {p : Point} {b : Bool} {x y t : ℕ}

theorem Slice.span (h : Slice ℓ V I a) (b : Bool) :
    V.lo b + 2*a b + 128 ≤ V.hi b + 1 := by
  have hw := h.wide b
  rw [Box.card_axis] at hw
  have := h.deep b
  omega

/-- A coordinate clears the two collars perpendicular to it. -/
def Core (V : Box) (a : Bool → ℕ) (b : Bool) (x : ℕ) : Prop :=
  V.lo b + a b ≤ x ∧ x + a b ≤ V.hi b

def base (V : Box) (a : Bool → ℕ) (b : Bool) := V.lo b + a b

theorem Slice.base_core (h : Slice ℓ V I a) (b : Bool) :
    Core V a b (base V a b) := by
  have := h.span b
  unfold Core base
  omega

theorem Core.bounds (hx : Core V a b x) : x ∈ V.axis b := by
  rw [Box.mem_axis]
  unfold Core at hx
  omega

theorem active_of_core (h : ∀ b, Core V a b (coord b p)) : p ∈ active V I a := by
  refine mem_active.mpr ⟨Box.mem_sites.mpr fun b => (h b).bounds, ?_⟩
  intro i _ ho
  have hc := h i.face.normal
  have hd := ho.1
  unfold Core at hc
  unfold Face.depth at hd
  split at hd <;> omega

/-- An admissible move along one coordinate is either in a core row,
or confined to one outer collar. -/
def PathOK (V : Box) (a : Bool → ℕ) (b : Bool) (t x y : ℕ) : Prop :=
  Core V a (!b) t ∨ x = y ∨ max x y ≤ V.lo b + a b ∨ V.hi b ≤ min x y + a b

theorem Slice.segment (h : Slice ℓ V I a) (hp : atLine b x t ∈ active V I a)
    (hy : Core V a b y) (hok : PathOK V a b t x y)
    {z : ℕ} (hz : min x y ≤ z ∧ z ≤ max x y) :
    atLine b z t ∈ active V I a := by
  obtain ⟨hs,hs'⟩ := mem_active.mp hp
  obtain ⟨hx,ht⟩ := Box.mem_line.mp hs
  rw [Box.mem_axis] at hx
  unfold Core at hy
  refine mem_active.mpr ⟨Box.mem_line.mpr ⟨Box.mem_axis.mpr (by omega), ht⟩, ?_⟩
  intro i hi ho
  obtain ⟨hd,hc⟩ := ho
  by_cases he : i.face.normal = b
  · apply hs' i hi
    simp only [Incidence.omits, Face.depth, Incidence.contains, he, coord_line,
      coord_other] at hd hc ⊢
    refine ⟨?_,hc⟩
    split at hd <;> split <;> first | contradiction | omega
  · have he' : i.face.normal = !b := by cases b <;> cases hn : i.face.normal <;> simp_all
    have hl := h.length i hi
    have h₁ := h.leftGap i hi
    have h₂ := h.rightGap i hi
    have h₃ := h.deep b
    simp only [Face.depth, Incidence.contains, he', Bool.not_not, coord_line,
      coord_other] at h₁ h₂ hd hc
    rcases hok with hcore | hok
    · unfold Core at hcore
      split at hd <;> omega
    · apply hs' i hi
      simp only [Incidence.omits, Face.depth, Incidence.contains, he', Bool.not_not,
        coord_line, coord_other]
      exact ⟨hd, by omega⟩

theorem linked_segment {W : Finset Point}
    (hs : ∀ z, min x y ≤ z ∧ z ≤ max x y → atLine b z t ∈ W) :
    linked side W (atLine b x t) (atLine b y t) := by
  intro f hf
  have main : ∀ m n, m ≤ n →
      (∀ z, m ≤ z → z ≤ n → atLine b z t ∈ W) →
      (f (atLine b m t) ↔ f (atLine b n t)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ n hmn ih =>
      intro h
      refine (ih fun z hz hz' => h z hz (by omega)).trans
        (hf _ (h n hmn (by omega)) _ (h (n+1) (by omega) le_rfl) ?_)
      cases b <;> simp [side,touch,atLine] <;> omega
  rcases le_total x y with he | he
  · exact main x y he fun z _ _ => hs z (by omega)
  · exact (main y x he fun z _ _ => hs z (by omega)).symm

theorem Slice.path (h : Slice ℓ V I a) (hp : atLine b x t ∈ active V I a)
    (hy : Core V a b y) (hok : PathOK V a b t x y) :
    atLine b y t ∈ active V I a ∧
    linked side (active V I a) (atLine b x t) (atLine b y t) := by
  exact ⟨h.segment hp hy hok (by omega), linked_segment fun _ => h.segment hp hy hok⟩

def project (V : Box) (a : Bool → ℕ) (b : Bool) (x : ℕ) :=
  max (V.lo b + a b) (min x (V.hi b - a b))

theorem Slice.link_base (h : Slice ℓ V I a) (hp : p ∈ active V I a) :
    linked side (active V I a) p (base V a true, base V a false) := by
  let x := project V a true p.1
  have hx : Core V a true x := by
    have := h.span true
    unfold x project Core
    omega
  have hok : PathOK V a true p.2 p.1 x := by
    have := h.span true
    right
    unfold x project
    omega
  obtain ⟨hp',hl⟩ := h.path (b:=true) (x:=p.1) (t:=p.2) hp hx hok
  obtain ⟨hp'',hl'⟩ := h.path (x:=p.2) (t:=x) hp' (h.base_core false) (Or.inl hx)
  have hl'' := (h.path (x:=x) (t:=base V a false) hp'' (h.base_core true)
    (Or.inl (h.base_core false))).2
  exact fun f hf => (hl f hf).trans ((hl' f hf).trans (hl'' f hf))

theorem Slice.island (h : Slice ℓ V I a) : FinalLayer.island side (active V I a) := by
  refine ⟨⟨(base V a true,base V a false),active_of_core ?_⟩, ?_⟩
  · intro b
    cases b <;> exact h.base_core _
  · intro p hp q hq f hf
    exact (h.link_base hp f hf).trans (h.link_base hq f hf).symm

end Paper.ContourShape
