import Paper.RouteDualOpen
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# SM 1364. Exact correspondence between dual vertices and real faces

Each component of the complement of the embedded augmented graph
contains exactly one of the specified dual vertices. Its valid label
recovers that entire component. The exterior is distinguished by
being the only unbounded face.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve
noncomputable section

variable {n : ℕ} {V : Finset Point} {f g : Face} {z : Plane}

theorem region_component (hv : V ⊆ grid n) (hf : valid n V f) (hz : z ∈ region n f) :
    connectedComponentIn {w | ¬OnGrid n V w} z = region n f := by
  let S := {w | ¬OnGrid n V w}
  let W := ⋃ g : {g : Face // valid n V g ∧ g ≠ f}, region n g.val
  have hw : IsOpen W := isOpen_iUnion fun g => region_open n g.val
  have hd : Disjoint (region n f) W := by
    apply Set.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h₂
    exact g.2.2 (region_unique g.2.1 hf hg h₁)
  have hs : S ⊆ region n f ∪ W := by
    intro w h
    obtain ⟨g,hg,hw'⟩ := region_covers hv h
    by_cases he : g = f
    · exact .inl (he ▸ hw')
    exact .inr (Set.mem_iUnion.mpr ⟨⟨g,hg,he⟩,hw'⟩)
  have hsub : region n f ⊆ S := fun _ hw' => region_clear hv hf hw'
  exact Set.Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union (region_open n f)
      hw hd ((connectedComponentIn_subset S z).trans hs)
      ⟨z,mem_connectedComponentIn (hsub hz),hz⟩)
    ((region_preconnected n f).subset_connectedComponentIn hz hsub)

theorem center_component (hv : V ⊆ grid n) (hf : valid n V f) :
    connectedComponentIn {w | ¬OnGrid n V w} (center f) = region n f :=
  region_component hv hf (center_mem hf)

theorem center_injective (hf : valid n V f) (hg : valid n V g)
    (h : center f = center g) : f = g :=
  region_unique hf hg (center_mem hf) (h.symm ▸ center_mem hg)

/-- The quantifier ranges over all complementary components by
choosing an arbitrary point z outside the whole primal drawing. -/
theorem one_vertex_per_face (hv : V ⊆ grid n) (hz : ¬OnGrid n V z) :
    ∃! f, valid n V f ∧ center f ∈ connectedComponentIn {w | ¬OnGrid n V w} z := by
  obtain ⟨f,hf,h⟩ := region_covers hv hz
  rw [region_component hv hf h]
  exact ⟨f,⟨hf,center_mem hf⟩,fun g hg => region_unique hg.1 hf (center_mem hg.1) hg.2⟩

theorem bounded_region_iff (n : ℕ) (f : Face) :
    Bornology.IsBounded (region n f) ↔ f ≠ none := by
  obtain _|⟨p,tag⟩ := f
  · refine ⟨fun h _ => ?_,fun h => (h rfl).elim⟩
    obtain ⟨C,hC⟩ := h.exists_norm_le
    have h₂ := hC (C+1,-1) (.inr (.inl (by norm_num)))
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at h₂
    linarith only [h₂.1,le_abs_self (C+1)]
  refine ⟨fun _ => by simp,fun _ => isBounded_iff_forall_norm_le.mpr ?_⟩
  refine ⟨max ((p.1:ℝ)+1) ((p.2:ℝ)+1),fun w hw => ?_⟩
  have h : Interior p w := by cases tag; exact hw; exact hw.1
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ((Nat.cast_nonneg _).trans h.1.1.le),
    abs_of_nonneg ((Nat.cast_nonneg _).trans h.2.1.le)]
  exact max_le_max h.1.2.le h.2.2.le

theorem exterior_iff (hv : V ⊆ grid n) (hz : ¬OnGrid n V z) :
    ¬Bornology.IsBounded (connectedComponentIn {w | ¬OnGrid n V w} z) ↔
      z ∈ region n none := by
  obtain ⟨f,hf,h⟩ := region_covers hv hz
  rw [region_component hv hf h,bounded_region_iff,not_not]
  exact ⟨fun he => he ▸ h,fun he => region_unique hf (by trivial) h he⟩

end
end Paper.RouteDual
