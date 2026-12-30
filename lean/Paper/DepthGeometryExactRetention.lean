import Paper.DepthGeometrySingleSlice

/-!
# Retention of a singleton for the actual measured cut
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.DepthProof Paper.ShellJoint Paper.ShellCut Paper.SwapScheduleConcrete
open Paper.Circuit Paper.LocalGeometry
open scoped Classical

namespace Examples

variable {L d ℓ : ℕ} {σ : ℕ → Fin 4} {p : Point}

/-- Without boundary strips every wire of a nontrivial rectangle is
touched during the last four layers. -/
theorem wire_of_site (F : Family L d ℓ (Fin 1)) (hσ : Cyclic σ)
    (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (hd : 4 ≤ d)
    (hI : F.I 0 = ∅) (hwide : 2 ≤ ((F.V 0).axis false).card)
    (hp : p ∈ (F.V 0).sites) :
    ∃ x : (F.cut σ hw).Wire, (F.cut σ hw).point x = p := by
  obtain ⟨x,rfl⟩ := from_grid (F.hV 0 hp)
  have ht : x ∈ (F.cut σ hw).touched := by
    by_contra hn
    have he : siteToPoint x ∈ idle σ L d (F.V 0) (F.I 0) (F.V 0).sites := by
      refine mem_filter.mpr ⟨hp,?_⟩
      intro e he
      exact ⟨fun h => hn ((F.touched_iff σ hw x 0 hp).mpr ⟨e,he,Or.inl h⟩),
        fun h => hn ((F.touched_iff σ hw x 0 hp).mpr ⟨e,he,Or.inr h⟩)⟩
    refine idle_not_active hσ hd (F.hV 0) hwide he (mem_active.mpr ⟨hp,?_⟩)
    simp [hI]
  exact ⟨⟨x,ht⟩,rfl⟩

/-- Reading every output and accepting a one-site support suffices for
the original restricted Pauli test with the empty idle pattern. The
terminal swap label may contain more sites. -/
theorem cut_retains (F : Family L d ℓ (Fin 1)) (hσ : Cyclic σ)
    (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (hd : 4 ≤ d)
    (hI : F.I 0 = ∅) (hwide : 2 ≤ ((F.V 0).axis false).card)
    (ok : Labels → Prop) (ha : ok {p}) (hp : p ∈ F.A 0)
    (H : Labels) (hH : H ⊆ (F.V 0).sites) (hpH : p ∈ H) :
    let C := F.cut σ hw
    ∃ h : Nonempty C.Wire,
      ∃ A ∈ retainedLabels (C.inputCoeff univ (F.Accept (fun _ => ok)) h ∅),
        A.image C.point = H := by
  let C := F.cut σ hw
  obtain ⟨w,hwP⟩ := wire_of_site F hσ hw hd hI hwide (F.hA 0 hp)
  have hwA : w.1 ∈ C.allowed := mem_biUnion.mpr
    ⟨0,mem_univ _,mem_physical.mpr (show C.point w ∈ F.A 0 from hwP.symm ▸ hp)⟩
  have hc : (C.combine univ {w} ∅).image (fun x => siteToPoint x.1) = {p} := by
    ext q
    rw [mem_image,mem_singleton]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨_,hw'|hw'⟩ := mem_filter.mp hz
      · obtain ⟨u,hu,he⟩ := hw'
        rw [mem_singleton] at hu
        subst u
        rw [← he]
        exact hwP
      · obtain ⟨u,hu,_⟩ := hw'
        simp at hu
    · intro hq
      subst q
      exact ⟨⟨w.1,mem_inter.mpr ⟨hwA,mem_univ _⟩⟩,mem_filter.mpr
        ⟨mem_univ _,Or.inl ⟨w,mem_singleton_self _,rfl⟩⟩,hwP⟩
  have hf : {w} ∈ C.family univ (F.Accept (fun _ => ok)) ∅ := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨hwA,mem_univ _⟩⟩)),?_⟩
    intro i
    have he : i = 0 := Subsingleton.elim _ _
    rw [hc,he,inter_eq_left.mpr (singleton_subset_iff.mpr (F.hA 0 hp))]
    exact ha
  let A := univ.filter fun x : C.Wire => C.point x ∈ H
  have hwa : w ∈ A := mem_filter.mpr ⟨mem_univ _,hwP.symm ▸ hpH⟩
  have huw : w ∈ C.relaxedSites := mem_filter.mpr ⟨mem_univ _,hwA⟩
  refine ⟨⟨w⟩,A,singleton_retained huw hwa hf _ _,?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hx).2
  · intro hq
    obtain ⟨x,hx⟩ := wire_of_site F hσ hw hd hI hwide (hH hq)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hq⟩,hx⟩

end Examples

end

end Paper.DepthGeometry
