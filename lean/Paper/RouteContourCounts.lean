import Paper.RouteContourSurvivors

/-!
# S11. Count the contours retained by the printed erasure rule

The five families below use the actual edge lengths, the two kinds of
physical trace and the exact turn-distance test at the two endpoints.
The geometric covering of exceptional starts is applied after this split.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape ContourShape.Corners
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)
open scoped Classical

noncomputable section

variable {W : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ c : ℕ} {C : Finset Edge} {m : Fin 4}

def shortLoops (W : Finset Point) (C : Finset Edge) :=
  C.card ≤ 104 ∧ ∃ l, Loop W C l

def longLoops (W : Finset Point) (C : Finset Edge) :=
  104 < C.card ∧ ∃ l, Loop W C l

def ordinaryArcs (W : Finset Point) (C : Finset Edge) :=
  C.card ≤ 56 ∧ ∃ l, Arc W C l ∧ (Away W C.card (start l) ∨ Away W C.card (finish l))

def longArcs (W : Finset Point) (C : Finset Edge) :=
  56 < C.card ∧ ∃ l, Arc W C l

def exceptionalArcs (W : Finset Point) (C : Finset Edge) :=
  C.card ≤ 56 ∧ ∃ l, Arc W C l ∧ ¬(Away W C.card (start l) ∨ Away W C.card (finish l))

theorem five_cases (h : Contour W C) :
    shortLoops W C ∨ longLoops W C ∨ ordinaryArcs W C ∨ longArcs W C ∨ exceptionalArcs W C := by
  obtain ⟨l,hl|ha⟩ := h
  · rcases le_or_gt C.card 104 with hk|hk
    · exact .inl ⟨hk,l,hl⟩
    · exact .inr (.inl ⟨hk,l,hl⟩)
  right; right
  rcases le_or_gt C.card 56 with hk|hk
  · by_cases ho : Away W C.card (start l) ∨ Away W C.card (finish l)
    · exact .inl ⟨hk,l,ha,ho⟩
    · exact .inr (.inr ⟨hk,l,ha,ho⟩)
  · exact .inr (.inl ⟨hk,l,ha⟩)

/-- Use the physical areas for the length cutoffs and the positively
oriented signed areas for the two finite walk counts. -/
theorem counts (h : Slice ℓ V I a) (m : Fin 4) (hc : 867 ≤ c) :
    let W := active V I a
    ContourPressure.Counts card (survivors W m (c / 1000 : ℝ)) c V.sites.card
      (perimeter W) (turns W).card := by
  intro W
  let S := survivors W m (c / 1000 : ℝ)
  let g := geometricChart h
  have hθ : (0.867:ℝ) ≤ (c:ℝ)/1000 := by
    have hl : (867:ℝ) ≤ c := by exact_mod_cast hc
    linarith
  refine ⟨S.filter (shortLoops W), S.filter (longLoops W), S.filter (ordinaryArcs W),
    S.filter (longArcs W), S.filter (exceptionalArcs W),?_,?_,?_,?_,?_,?_,?_⟩
  · intro C hs
    change C ∈ S at hs
    simp only [mem_union,mem_filter,hs,true_and,or_assoc]
    exact five_cases (mem_survivors.mp hs).1
  · intro C hm
    obtain ⟨hs,hk,l,hl⟩ := mem_filter.mp hm
    exact ⟨RouteAreas.loop_cutoff hl hθ (survivor_sites h hs (.inl ⟨hl,hk⟩)),
      hk,RouteAreas.loop_even hl⟩
  · intro C hm
    obtain ⟨_,hk,l,hl⟩ := mem_filter.mp hm
    refine ⟨?_,RouteAreas.loop_even hl⟩
    obtain ⟨k,he⟩ := RouteAreas.loop_even hl
    omega
  · intro C hm
    obtain ⟨hs,hk,l,ha,ho⟩ := mem_filter.mp hm
    have hf := ho.imp (away_iff_flat h hk).mp (away_iff_flat h hk).mp
    exact ⟨RouteAreas.ordinary_cutoff ha hf hθ (survivor_sites h hs (.inr ⟨ha,hk,ho⟩)),hk⟩
  · intro C hm
    exact (mem_filter.mp hm).2.1
  · intro C hm
    exact card_pos.mpr (mem_survivors.mp (mem_filter.mp hm).1).1.nonempty
  · intro k
    refine ⟨ContourWalk.short_bound (m := m) g.roots_card ?_ k,
      ContourWalk.long_bound (m := m) g.roots_card ?_ k,
      ContourWalk.flat_bound (m := m) (f := g.axis) g.F_card ?_ k,
      ContourWalk.arc_bound (m := m) g.pairs_card ?_ k,
      ContourWalk.exceptional_bound (m := m) g.bad_card ?_ k⟩
    · intro C hm
      obtain ⟨hs,hk,l,hl⟩ := mem_filter.mp hm
      exact ContourWalk.orient_loop g (mem_filter.mp hs).1 hl (survivor_area hs (.inl ⟨hl,hk⟩))
    · intro C hm
      obtain ⟨hs,_,l,hl⟩ := mem_filter.mp hm
      exact ⟨_,ContourWalk.tour_of_loop g (mem_filter.mp hs).1 hl⟩
    · intro C hm
      obtain ⟨hs,hk,l,ha,ho⟩ := mem_filter.mp hm
      exact ordinary_code h hs ha hk ho
    · intro C hm
      obtain ⟨hs,_,l,ha⟩ := mem_filter.mp hm
      exact ContourWalk.both_arc g (mem_filter.mp hs).1 ha
    · intro C hm
      obtain ⟨hs,hk,l,ha,ho⟩ := mem_filter.mp hm
      exact exceptional_code h hs ha hk ho

end
end Paper.RouteContour
