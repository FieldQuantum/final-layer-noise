import Paper.RouteContourErase
import Paper.RouteAreasCutoff

/-!
# S11. Orienting exactly the surviving contours

At zero temperature no nonempty contour has a zero-cost flip. Thus
the zero-temperature catalogue provides all possible aligned traces.
We filter it only by the prescribed short-contour deletion test.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape ContourShape.Corners
open FinalLayer (Point)
open DepthGeometry (Box Incidence active Aligned)
open scoped Classical

noncomputable section

variable {W S : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ c : ℕ} {l : List Vertex} {C : Finset Edge} {θ : ℝ} {m : Fin 4}

theorem zero_catalogue :
    C ∈ catalogue W m 0 ↔ Contour W C ∧ (∃ S ⊆ W, Aligned W S m ∧ C ⊆ walls W S) := by
  rw [mem_catalogue]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  rintro ⟨U,_,hw,hc⟩
  rw [zero_mul] at hc
  have hu : U = ∅ := by
    by_contra hn
    have hp : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    exact (not_lt_of_ge hc) (mul_pos hp (Real.log_pos (by norm_num)))
  rw [hu] at hw
  exact h.1.nonempty.ne_empty (by simpa [walls,FinalLayer.badEdges] using hw.symm)

def survivors (W : Finset Point) (m : Fin 4) (θ : ℝ) :=
  (catalogue W m 0).filter fun C => ¬Erase W θ C

theorem mem_survivors :
    C ∈ survivors W m θ ↔ Contour W C ∧
      (∃ S ⊆ W, Aligned W S m ∧ C ⊆ walls W S) ∧ ¬Erase W θ C := by
  rw [survivors,mem_filter,zero_catalogue,and_assoc]

theorem kept_subset (hs : S ⊆ W) (ha : Aligned W S m) (θ : ℝ) :
    keep W θ S ⊆ survivors W m θ := by
  intro C hc
  obtain ⟨hf,hn⟩ := mem_filter.mp hc
  have hd := (family_runs W S).decomposition
  exact mem_survivors.mpr ⟨hd.contours _ hf,⟨S,hs,ha,hd.subset hf⟩,hn⟩

theorem survivor_area (hc : C ∈ survivors W m θ) (he : Eligible W C l) :
    θ * C.card < |(area l : ℝ)| * Real.log 2 :=
  lt_of_not_ge fun h => (mem_survivors.mp hc).2.2 ⟨l,he,h⟩

theorem survivor_sites (h : Slice ℓ V I a) (hc : C ∈ survivors (active V I a) m θ)
    (he : Eligible (active V I a) C l) :
    θ * C.card < ((Winding.enclosed (active V I a) l).card : ℝ) * Real.log 2 := by
  rw [he.physical_area h]
  exact survivor_area hc he

/-- The orientation uses the exact unshifted area threshold and applies
at either choice of the clear endpoint. -/
theorem ordinary_code (h : Slice ℓ V I a)
    (hs : C ∈ survivors (active V I a) m (c/1000:ℝ))
    (ha : Arc (active V I a) C l) (hk : C.card ≤ 56)
    (ho : Away (active V I a) C.card (start l) ∨ Away (active V I a) C.card (finish l)) :
    ContourWalk.Flat m (normal (active V I a)) ((starts V I a).image Prod.fst) c C := by
  obtain ⟨e,d,hc,he,hd⟩ := ContourWalk.crossing_arc (geometricChart h) (mem_filter.mp hs).1 ha
  change e ∈ starts V I a at he
  change d ∈ starts V I a at hd
  have h₁ : (start l,e.2) ∈ starts V I a := by rw [← hc.src]; exact he
  have h₂ : (finish l,d.2) ∈ starts V I a := by rw [← hc.back.src]; exact hd
  have hu := h.mem_starts.mp h₁
  have hv := h.mem_starts.mp h₂
  have he' := RouteAreas.endpoints (RouteAreas.trace_nonempty ha.toTrace)
  have hn := RouteAreas.trace_near ha.toTrace he'.1 he'.2
  have hf : Agree (active V I a) (start l) e.2 (finish l) d.2 := by
    rcases ho with ho|ho
    · exact (ho.flat h hk).agree hn hu hv
    · exact ((ho.flat h hk).agree hn.symm hv hu).symm
  obtain ⟨hf,haxis,_⟩ := hf
  have htest : ContourWalk.survives c C.card (area l) :=
    survivor_area hs (Or.inr ⟨ha,hk,ho⟩)
  rw [ContourWalk.physical_area] at htest
  refine ContourWalk.orient_arc hc (mem_image_of_mem Prod.fst h₁)
    (mem_image_of_mem Prod.fst h₂) hf ?_ ?_ ?_ htest
  · rcases haxis with ⟨hb,hy,_,_⟩ | ⟨hb,hy,_,_⟩ <;> rw [hb] <;> exact hy
  · rw [hc.back.src]
    rcases haxis with ⟨hb,_,_,hx⟩ | ⟨hb,_,_,hx⟩ <;> simp [ContourWalk.X,hb,hx]
  · rw [hc.src]
    rcases haxis with ⟨hb,_,hx,_⟩ | ⟨hb,_,hx,_⟩ <;> simp [ContourWalk.X,hb,hx]

/-- Both directed starts are covered in the exceptional case, including
the possibility of coincident endpoint vertices. -/
theorem exceptional_code (h : Slice ℓ V I a) (hs : C ∈ survivors (active V I a) m θ)
    (ha : Arc (active V I a) C l) (hk : C.card ≤ 56)
    (ho : ¬(Away (active V I a) C.card (start l) ∨ Away (active V I a) C.card (finish l))) :
    ContourWalk.Both m (nearTurns V I a C.card) C := by
  obtain ⟨e,d,hc,he,hd⟩ := ContourWalk.crossing_arc (geometricChart h) (mem_filter.mp hs).1 ha
  change e ∈ starts V I a at he
  change d ∈ starts V I a at hd
  refine ⟨_,_,_,_,_,hc,exceptional_start h hk he ?_,exceptional_start h hk hd ?_⟩
  · rw [hc.src]
    exact fun hx => ho (Or.inl hx)
  · rw [hc.back.src]
    exact fun hx => ho (Or.inr hx)

end
end Paper.RouteContour
