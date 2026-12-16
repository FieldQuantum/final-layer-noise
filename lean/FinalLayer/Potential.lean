import FinalLayer.Animals

/-! A discrete replacement for the planar dual argument. A coloring of
the inner boundary, constant on its eight-neighbor edges, determines a
curl-free edge weight on each elementary face. Its primitive on an open
rectangle is constructed by summation from one corner. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

open scoped Classical in
def rim (D V : Finset Point) : Finset Point :=
  V.filter fun x => ∃ y ∈ D \ V, side x y

theorem rim_mem {D V : Finset Point} {x : Point} :
    x ∈ rim D V ↔ x ∈ V ∧ ∃ y ∈ D \ V, side x y := by
  classical
  exact mem_filter

def label (V : Finset Point) (x : Point) : ℤ := if x ∈ V then 1 else 0

open scoped Classical in
def bitVal (f : Point → Prop) (x : Point) : ℤ := if f x then 1 else 0

def flow (V : Finset Point) (f : Point → Prop) (x y : Point) :=
  (if x ∈ V then bitVal f x else bitVal f y) * (label V y - label V x)

def primitive (e : Point → Point → ℤ) (x : Point) :=
  (∑ i ∈ range x.1, e (i,0) (i+1,0)) +
  (∑ j ∈ range x.2, e (x.1,j) (x.1,j+1))

theorem face_color {D V S : Finset Point} {f : Point → Prop}
    (hf : ConstantOnEdges touch (rim D V) f)
    (hs : S ⊆ D) (ht : ∀ x ∈ S, ∀ y ∈ S, touch x y) :
    ∃ t : ℤ, ∀ x ∈ S, ∀ y ∈ S, side x y →
      flow V f x y = t * (label V y - label V x) := by
  classical
  have he : ∃ t : ℤ, ∀ x ∈ S, x ∈ rim D V → bitVal f x = t := by
    by_cases h : ∃ x ∈ S, x ∈ rim D V
    · obtain ⟨x,hx,hr⟩ := h
      refine ⟨bitVal f x,?_⟩
      intro y hy hy'
      unfold bitVal
      simp only [hf y hy' x hr (ht y hy x hx)]
    · exact ⟨0,fun x hx hr => False.elim (h ⟨x,hx,hr⟩)⟩
  obtain ⟨t,h⟩ := he
  refine ⟨t,?_⟩
  intro x hx y hy he
  by_cases vx : x ∈ V <;> by_cases vy : y ∈ V
  · simp [flow,label,vx,vy]
  · have hr := (rim_mem (D := D)).mpr ⟨vx,y,mem_sdiff.mpr ⟨hs hy,vy⟩,he⟩
    simp [flow,vx,h x hx hr]
  · have hr := (rim_mem (D := D)).mpr ⟨vy,x,mem_sdiff.mpr ⟨hs hx,vx⟩,side_symm he⟩
    simp [flow,vx,h y hy hr]
  · simp [flow,label,vx,vy]

variable {n : ℕ} {V : Finset Point} {f : Point → Prop}

theorem face_square (hf : ConstantOnEdges touch (rim (grid n) V) f) (i j : ℕ)
    (hi : i+1 < n) (hj : j+1 < n) :
    flow V f (i,j) (i+1,j) + flow V f (i+1,j) (i+1,j+1) =
      flow V f (i,j) (i,j+1) + flow V f (i,j+1) (i+1,j+1) := by
  let S := Icc i (i+1) ×ˢ Icc j (j+1)
  have hs : S ⊆ grid n := by
    intro x hx
    simp only [S,mem_product,mem_Icc] at hx
    exact grid_mem.mpr (by omega)
  have ht : ∀ x ∈ S, ∀ y ∈ S, touch x y := by
    intro x hx y hy
    simp only [S,mem_product,mem_Icc] at hx hy
    unfold touch
    omega
  obtain ⟨t,h⟩ := face_color hf hs ht
  have ha : (i,j) ∈ S := by simp [S]
  have hb : (i+1,j) ∈ S := by simp [S]
  have hc : (i+1,j+1) ∈ S := by simp [S]
  have hd : (i,j+1) ∈ S := by simp [S]
  rw [h _ ha _ hb ⟨ht _ ha _ hb, Or.inr rfl⟩, h _ hb _ hc ⟨ht _ hb _ hc,Or.inl rfl⟩,
    h _ ha _ hd ⟨ht _ ha _ hd,Or.inl rfl⟩, h _ hd _ hc ⟨ht _ hd _ hc,Or.inr rfl⟩]
  ring

theorem primitive_right (e : Point → Point → ℤ) (i j : ℕ) :
    primitive e (i,j+1) - primitive e (i,j) = e (i,j) (i,j+1) := by
  simp [primitive,sum_range_succ]

theorem primitive_down (hf : ConstantOnEdges touch (rim (grid n) V) f) (i j : ℕ)
    (hi : i+1 < n) (hj : j < n) :
    primitive (flow V f) (i+1,j) - primitive (flow V f) (i,j) = flow V f (i,j) (i+1,j) := by
  induction j with
  | zero => simp [primitive,sum_range_succ]
  | succ j ih =>
    linarith [ih (by omega),primitive_right (flow V f) i j, primitive_right (flow V f) (i+1) j,
      face_square hf i j hi hj]

theorem flow_reverse (V : Finset Point) (f : Point → Prop) (x y : Point) :
    flow V f y x = -flow V f x y := by
  by_cases hx : x ∈ V <;> by_cases hy : y ∈ V <;> simp [flow,label,hx,hy]

theorem primitive_side (hf : ConstantOnEdges touch (rim (grid n) V) f)
    {x y : Point} (hx : x ∈ grid n) (hy : y ∈ grid n) (hs : side x y) :
    primitive (flow V f) y - primitive (flow V f) x = flow V f x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  simp only [grid_mem,side,touch] at hx hy hs
  have hcases : (i = k ∧ j = l) ∨ (k = i ∧ l = j+1) ∨ (i = k ∧ j = l+1) ∨
      (k = i+1 ∧ l = j) ∨ (i = k+1 ∧ j = l) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [flow]
  · exact primitive_right _ _ _
  · rw [flow_reverse, ← primitive_right (flow V f)]; ring
  · exact primitive_down hf _ _ (by omega) (by omega)
  · rw [flow_reverse, ← primitive_down hf _ _ (by omega) (by omega)]; ring

theorem primitive_inside (hf : ConstantOnEdges touch (rim (grid n) V) f)
    (hv : V ⊆ grid n) {x y : Point} (hx : x ∈ V) (hy : y ∈ V) (ht : touch x y) :
    primitive (flow V f) x = primitive (flow V f) y := by
  let z := (x.1,y.2)
  have hz : z ∈ grid n := grid_mem.mpr ⟨(grid_mem.mp (hv hx)).1,(grid_mem.mp (hv hy)).2⟩
  have ha : side x z := ⟨by unfold touch z; dsimp; unfold touch at ht; omega, Or.inl rfl⟩
  have hb : side z y := ⟨by unfold touch z; dsimp; unfold touch at ht; omega, Or.inr rfl⟩
  have h₁ := primitive_side hf (hv hx) hz ha
  have h₂ := primitive_side hf hz (hv hy) hb
  by_cases h : z ∈ V
  · simp [flow,label,hx,hy,h] at h₁ h₂
    linarith
  · have h₃ := hf x (rim_mem.mpr ⟨hx,z,mem_sdiff.mpr ⟨hz,h⟩,ha⟩)
      y (rim_mem.mpr ⟨hy,z,mem_sdiff.mpr ⟨hz,h⟩,side_symm hb⟩) ht
    have he : bitVal f x = bitVal f y := by
      classical
      simp only [bitVal,h₃]
    simp [flow,label,hx,hy,h,he] at h₁ h₂
    linarith

end
end FinalLayer
