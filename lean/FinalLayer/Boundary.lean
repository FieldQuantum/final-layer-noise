import FinalLayer.Potential

/-! The boundary of the component containing the occupied path. The
argument works in the finite open rectangle, including corners. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {n : ℕ} {V A : Finset Point} {p a b : Point}

theorem linked_value {X Y : Type*} {E : X → X → Prop} {S : Finset X} {x y : X}
    (h : linked E S x y) (f : X → Y)
    (hf : ∀ u ∈ S, ∀ v ∈ S, E u v → f u = f v) : f x = f y := by
  have he := h (fun z => f x = f z) (by
    intro u hu v hv h₀
    dsimp only
    rw [hf _ hu _ hv h₀])
  exact he.mp rfl

theorem linked_mono {X : Type*} {E : X → X → Prop} {S T : Finset X} {x y : X}
    (h : linked E S x y) (hs : S ⊆ T) : linked E T x y :=
  fun f hf => h f (fun u hu v hv => hf u (hs hu) v (hs hv))

theorem rim_link (hv : V ⊆ grid n) (hi : island touch V)
    (ho : ∀ x ∈ V, ∀ y ∈ grid n \ V, side x y → linked side (grid n \ V) p y)
    (ha : a ∈ rim (grid n) V) (hb : b ∈ rim (grid n) V) :
    linked touch (rim (grid n) V) a b := by
  classical
  intro f hf
  let u := primitive (flow V f)
  have hconst : ∀ x ∈ V, ∀ y ∈ V, u x = u y := by
    intro x hx y hy
    exact linked_value (hi.2 x hx y hy) u
      (fun _ hu _ hv' h => primitive_inside hf hv hu hv' h)
  have hdiff : ∀ x ∈ rim (grid n) V, u p - u x = -bitVal f x := by
    intro x hx
    obtain ⟨h, y, hy, he⟩ := rim_mem.mp hx
    have h₀ : u p = u y := by
      apply linked_value (ho _ h _ hy he)
      intro s hs t ht hst
      obtain ⟨hs,hs'⟩ := mem_sdiff.mp hs
      obtain ⟨ht,ht'⟩ := mem_sdiff.mp ht
      have hh := primitive_side hf hs ht hst
      simp [flow,label,hs',ht'] at hh
      exact (sub_eq_zero.mp hh).symm
    rw [h₀]
    simpa [flow,label,h,(mem_sdiff.mp hy).2] using primitive_side hf (hv h) (mem_sdiff.mp hy).1 he
  have he := hdiff a ha
  rw [hconst a (rim_mem.mp ha).1 b (rim_mem.mp hb).1,hdiff b hb] at he
  have hbits := neg_inj.mp he
  by_cases h₁ : f a <;> by_cases h₂ : f b <;> simp [bitVal,h₁,h₂] at hbits ⊢

/-- U is the unoccupied side-connected component at p. V is the
eight-connected component at a after U has been removed. -/
theorem enclosing_region (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hp : p ∈ grid n \ A) :
    ∃ V ⊆ grid n, a ∈ V ∧ b ∈ V ∧ p ∉ V ∧ island touch V ∧
      (∀ x ∈ rim (grid n) V, x ∈ A ∧ ∃ y ∈ grid n \ A, side x y) ∧
      (∀ x ∈ rim (grid n) V, ∀ y ∈ rim (grid n) V, linked touch (rim (grid n) V) x y) := by
  let U := piece side (grid n \ A) p
  let V := piece touch (grid n \ U) a
  have hu : U ⊆ grid n \ A := piece_subset
  have hv : V ⊆ grid n \ U := piece_subset
  have hv' : V ⊆ grid n := hv.trans sdiff_subset
  have h₀ : A ⊆ grid n \ U := fun _ h =>
    mem_sdiff.mpr ⟨hs h, fun h' => (mem_sdiff.mp (hu h')).2 h⟩
  have he : ∀ x ∈ V, ∀ y ∈ grid n \ V, side x y → y ∈ U := by
    intro x hx y hy hxy
    by_contra h
    have hy' : y ∈ grid n \ U := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h⟩
    exact (mem_sdiff.mp hy).2 ((piece_closed (hv hx) hy' hxy.1).mp hx)
  have ho : U ⊆ grid n \ V := fun _ h => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (hu h)).1,fun hvx => (mem_sdiff.mp (hv hvx)).2 h⟩
  refine ⟨V,hv',piece_self (h₀ ha),piece_mem.mpr ⟨h₀ hb,linked_mono hab h₀⟩,
    fun h => (mem_sdiff.mp (hv h)).2 (piece_self hp),piece_island touch (h₀ ha),?_,?_⟩
  · intro x hx
    obtain ⟨h,y,hy,he'⟩ := rim_mem.mp hx
    have hy' := he x h y hy he'
    refine ⟨?_,y,hu hy',he'⟩
    by_contra hxa
    have hx' : x ∈ grid n \ A := mem_sdiff.mpr ⟨hv' h,hxa⟩
    exact (mem_sdiff.mp (hv h)).2 ((piece_closed hx' (hu hy') he').mpr hy')
  · intro x hx y hy
    apply rim_link (p := p) hv' (piece_island touch (h₀ ha)) _ hx hy
    intro u hu' v hv'' h
    exact linked_mono ((piece_island side hp).2 p (piece_self hp) v (he u hu' v hv'' h)) ho

end
end FinalLayer
