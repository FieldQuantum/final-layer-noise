import Paper.RouteContourOrdinary
import Paper.ReviewDepthCountSpacing

/-!
# S11. The neighbourhood of a short arc

A box of radius k can reach at most one side in each direction. When it
reaches two adjacent boundary strips, every cell touching the box sees a
single translated quadrant. With just one strip, only that side profile
occurs in the cell test. The width estimate uses twice the distances so
the bound also applies at odd circuit depth.
-/

set_option autoImplicit false

namespace Paper.RouteContour

open ContourSplit ContourShape ContourShape.Corners
open DepthGeometry (Box Incidence active Cyclic remaining)

noncomputable section

variable {V : Box} {I : Finset Incidence} {a : Bool → ℕ} {ℓ k : ℕ}
  {b e c : Bool} {u v x : Vertex} {s t : ℤ}

/-- A boundary strip contains the original face, the recessed face and
every connector. This test also allows points where the face is unchanged. -/
def Reaches (V : Box) (a : Bool → ℕ) (k : ℕ) (u : Vertex) (b e : Bool) : Prop :=
  ∃ r, (axis b u-r).natAbs ≤ k ∧ zone V a b e r

theorem Reaches.unique (h : Slice ℓ V I a) (hk : k ≤ 56)
    (he : Reaches V a k u b e) (hc : Reaches V a k u b c) : e = c := by
  obtain ⟨_,h₁,h₂⟩ := he
  obtain ⟨_,h₃,h₄⟩ := hc
  have := h.room b
  cases e <;> cases c <;> simp [zone] at h₂ h₄ ⊢ <;> omega

theorem Reaches.distance (hr : Reaches V a k u b e) (hv : Near k u v) :
    (axis b v - place V ⟨b,e⟩ 0).natAbs ≤ a b + 2*k := by
  obtain ⟨_,h₁,h₂⟩ := hr
  have := hv.coord b
  cases e <;> simp [place,zone,depth] at h₂ ⊢ <;> omega

/-- In units of half a lattice step, the two radii are d+2+4k and
2ℓ-(d+2). This keeps the strict comparison without rounding. -/
theorem adjacent_clearance {σ : ℕ → Fin 4} {d n : ℕ} (hσ : Cyclic σ)
    (hd : 550 ≤ d) (hℓ : 12*d ≤ 5*ℓ) (hk : k ≤ 56)
    (he : Reaches V (remaining σ d n) k u true e)
    (hc : Reaches V (remaining σ d n) k u false c) (hv : Near k u v) :
    2*(v.1 - place V ⟨true,e⟩ 0).natAbs ≤ d+2+4*k ∧
    2*(v.2 - place V ⟨false,c⟩ 0).natAbs ≤ d+2+4*k ∧
    d+2+4*k < 2*ℓ-(d+2) := by
  have hx := he.distance hv
  have hy := hc.distance hv
  have := hσ.remaining_bound d n true
  have := hσ.remaining_bound d n false
  simp only [axis,Bool.false_eq_true,↓reduceIte] at hx hy
  omega

theorem Reaches.collar (hr : Reaches V a k u b e) (hk : k ≤ 56)
    (hs : BoxNear k (axis b u) s) (ho : foot V b ≤ s ∧ s < top V b) :
    Collar V a ⟨b,e⟩ s := by
  obtain ⟨_,h₁,h₂⟩ := hr
  refine ⟨ho.1,ho.2,?_⟩
  cases e <;> simp [zone,BoxNear] at h₂ hs ⊢ <;> omega

/-- An inequality from the opposite side is automatically satisfied. -/
theorem Reaches.one_inequality (hr : Reaches V a k u b e) (h : Slice ℓ V I a)
    (hk : k ≤ 56) (hs : BoxNear k (axis b u) s) (t : ℤ) :
    band V I a b t s ↔
      if e then s < level V I a ⟨b,e⟩ t else level V I a ⟨b,e⟩ t ≤ s := by
  obtain ⟨_,h₁,h₂⟩ := hr
  have := h.room b
  have := lower_bounds V I a b t
  have := upper_bounds V I a b t
  cases e <;> simp [zone,BoxNear,band] at h₂ hs ⊢ <;> omega

theorem Reaches.tip_iff (hr : Reaches V a k u b e) (h : Slice ℓ V I a)
    (hk : k ≤ 56) (hs : BoxNear k (axis b u) s) (c : Bool) :
    (if e then s < tip V I a b e c else tip V I a b e c ≤ s) ↔
      band V I a b (anchor V ⟨!b,c⟩) s := by
  rw [hr.one_inequality h hk hs]
  simp only [tip,endpoint,Bool.not_not]

/-- Every cell touching the whole neighbourhood has the same two
translated half-plane tests, even at the outermost vertices. -/
theorem adjacent_quadrant (h : Slice ℓ V I a) (hk : k ≤ 56)
    (he : Reaches V a k u true e) (hc : Reaches V a k u false c)
    (hs : BoxNear k (axis true u) s) (ht : BoxNear k (axis false u) t) :
    cell (active V I a) (s,t) ↔
      (if e then s < tip V I a true e c else tip V I a true e c ≤ s) ∧
      (if c then t < tip V I a false c e else tip V I a false c e ≤ t) := by
  change cell _ (line true s t) ↔ _
  rw [line_cell,he.tip_iff h hk hs,hc.tip_iff h hk ht]
  have hx (ho : foot V true ≤ s ∧ s < top V true) :
      band V I a false s t ↔ band V I a false (anchor V ⟨true,e⟩) t :=
    h.corner_band (he.collar hk hs ho)
  have hy (ho : foot V false ≤ t ∧ t < top V false) :
      band V I a true t s ↔ band V I a true (anchor V ⟨false,c⟩) s :=
    h.corner_band (hc.collar hk ht ho)
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨(hy h₂.outer).mp h₁,(hx h₁.outer).mp h₂⟩,
    fun ⟨h₁,h₂⟩ => ⟨(hy h₂.outer).mpr h₁,(hx h₁.outer).mpr h₂⟩⟩

theorem misses_band (hu : foot V b ≤ axis b u ∧ axis b u ≤ top V b)
    (hm : ∀ c, ¬Reaches V a k u b c) (hs : BoxNear k (axis b u) s) (t : ℤ) :
    band V I a b t s := by
  apply band.inner
  have h₀ : foot V b + depth a b < axis b u - k := by
    by_contra hn
    exact hm false ⟨max (foot V b) (axis b u - k),
      by have := depth_nonneg a b; omega,by have := depth_nonneg a b; simp [zone]; omega⟩
  have h₁ : axis b u + k < top V b - depth a b := by
    by_contra hn
    exact hm true ⟨min (top V b) (axis b u + k),
      by have := depth_nonneg a b; omega,by have := depth_nonneg a b; simp [zone]; omega⟩
  unfold BoxNear at hs
  omega

theorem one_side (h : Slice ℓ V I a) (hk : k ≤ 56)
    (he : Reaches V a k u b e)
    (hu : foot V (!b) ≤ axis (!b) u ∧ axis (!b) u ≤ top V (!b))
    (hm : ∀ c, ¬Reaches V a k u (!b) c)
    (hs : BoxNear k (axis b u) s) (ht : BoxNear k (axis (!b) u) t) :
    cell (active V I a) (line b s t) ↔
      if e then s < level V I a ⟨b,e⟩ t else level V I a ⟨b,e⟩ t ≤ s := by
  rw [line_cell,and_iff_left (misses_band hu hm ht s),he.one_inequality h hk hs]

theorem arm_reaches (ha : Arm (active V I a) (u,x)) (k : ℕ) :
    (∀ b, foot V b ≤ axis b u ∧ axis b u ≤ top V b) ∧ ∃ b e, Reaches V a k u b e := by
  obtain ⟨b,e,z,t,he⟩ := ha.ray_cases
  have hu : u = line b z t := congrArg Prod.fst he
  have hv := ray_arm.mp (he ▸ ha)
  have hx := (line_cell.mp hv.1).1.outer
  have hy := (line_cell.mp hv.1).2.outer
  have ho (c : Bool) : foot V c ≤ axis c u ∧ axis c u ≤ top V c := by
    rw [hu]
    by_cases h : c = b
    · subst c
      rw [axis_line]
      cases e <;> simp [inward] at hx <;> omega
    · have h' : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      rw [axis_other]
      omega
  refine ⟨ho,?_⟩
  by_contra hh
  push_neg at hh
  rcases hv.2.2 with hc|hc <;>
    apply hc.2 <;> rw [line_cell] <;>
    refine ⟨misses_band (ho b) (hh b) ?_ _,misses_band (ho (!b)) (hh (!b)) ?_ _⟩ <;>
    rw [hu] <;> simp only [BoxNear,axis_line,axis_other,inward] <;> omega

/-- Full classification at either end of an actual short boundary arc. -/
theorem endpoint_neighbourhood {C : Finset Edge} {l : List Vertex}
    (h : Slice ℓ V I a) (ha : Arc (active V I a) C l)
    (hu : u = start l ∨ u = finish l) (hk : C.card ≤ 56) :
    let k := C.card
    (∃ e c, Reaches V a k u true e ∧ Reaches V a k u false c ∧
      ∀ s t, BoxNear k (axis true u) s → BoxNear k (axis false u) t →
        (cell (active V I a) (s,t) ↔
          (if e then s < tip V I a true e c else tip V I a true e c ≤ s) ∧
          (if c then t < tip V I a false c e else tip V I a false c e ≤ t))) ∨
    (∃ b e, Reaches V a k u b e ∧ (∀ c, ¬Reaches V a k u (!b) c) ∧
      ∀ s t, BoxNear k (axis b u) s → BoxNear k (axis (!b) u) t →
        (cell (active V I a) (line b s t) ↔
          if e then s < level V I a ⟨b,e⟩ t else level V I a ⟨b,e⟩ t ≤ s)) := by
  intro k
  obtain ⟨x,hx⟩ : ∃ x, Arm (active V I a) (u,x) := by
    rcases hu with rfl|rfl
    · exact (RouteAreas.endpoint_arms ha).1
    · exact (RouteAreas.endpoint_arms ha).2
  obtain ⟨ho,b,e,he⟩ := arm_reaches hx k
  by_cases hh : ∃ c, Reaches V a k u (!b) c
  · obtain ⟨c,hc⟩ := hh
    left
    cases b
    · exact ⟨c,e,hc,he,fun _ _ => adjacent_quadrant h hk hc he⟩
    · exact ⟨e,c,he,hc,fun _ _ => adjacent_quadrant h hk he hc⟩
  · push_neg at hh
    exact .inr ⟨b,e,he,hh,fun _ _ => one_side h hk he (ho _) hh⟩

end
end Paper.RouteContour
