import Paper.RouteContourOrdinary

/-!
# S11. Short physical contours

A witness can select either orientation and any admissible starting
vertex. We check that this does not change the classification, the
enclosed active sites, or the area tested in the removal rule.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourSplit.Winding ContourShape
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)

noncomputable section

variable {W : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ : ℕ} {l r : List Vertex} {v : Vertex} {C : Finset Edge}

/-- The two cutoffs and the strict endpoint-distance condition. -/
def Eligible (W : Finset Point) (C : Finset Edge) (l : List Vertex) : Prop :=
  (Loop W C l ∧ C.card ≤ 104) ∨
    (Arc W C l ∧ C.card ≤ 56 ∧
      (Away W C.card (start l) ∨ Away W C.card (finish l)))

theorem Eligible.trace (h : Eligible W C l) : Trace C l :=
  h.elim (fun h => h.1.toTrace) (fun h => h.1.toTrace)

theorem Eligible.contour (h : Eligible W C l) : Contour W C :=
  ⟨l,h.imp And.left And.left⟩

theorem Eligible.boundary (he : Eligible (active V I a) C l) (h : Slice ℓ V I a) :
    RouteAreas.boundaryClose (active V I a) (start l) (finish l) := by
  rcases he with ⟨hl,_⟩|⟨ha,hk,ho⟩
  · exact RouteAreas.loop_boundary hl
  · exact RouteAreas.arc_boundary ha (ho.imp (fun hx => hx.flat h hk) (fun hx => hx.flat h hk))

theorem Eligible.physical_area (he : Eligible (active V I a) C l) (h : Slice ℓ V I a) :
    ((enclosed (active V I a) l).card : ℝ) = |(area l : ℝ)| := by
  exact_mod_cast RouteAreas.physical_card he.contour he.trace (he.boundary h)

theorem Eligible.walls_eq (he : Eligible (active V I a) C l) (h : Slice ℓ V I a) :
    walls (active V I a) (enclosed (active V I a) l) = C :=
  enclosed_walls he.contour he.trace (he.boundary h).straight

theorem same_vertices (hl : Trace C l) (hr : Trace C r) (hv : v ∈ l) : v ∈ r := by
  have hit (t : List Vertex) (hn : 2 ≤ t.length) (hm : v ∈ t) :
      ∃ u, s(v,u) ∈ edgeList t := by
    induction t with
    | nil => simp at hn
    | cons b t ih =>
      cases t with
      | nil => simp at hn
      | cons c t =>
        rw [edgeList_step]
        rcases List.mem_cons.mp hm with rfl|hm
        · exact ⟨_,List.mem_cons_self ..⟩
        rcases List.mem_cons.mp hm with rfl|hm
        · exact ⟨b, List.mem_cons.mpr (Or.inl Sym2.eq_swap)⟩
        obtain ⟨u,hu⟩ := ih (by have := List.length_pos_of_mem hm; simp; omega)
          (List.mem_cons_of_mem _ hm)
        exact ⟨u,List.mem_cons_of_mem _ hu⟩
  obtain ⟨u,hu⟩ := hit _ hl.two hv
  rw [← List.mem_toFinset,hl.support,← hr.support,List.mem_toFinset] at hu
  exact (edgeList_mem hu).1

theorem arc_ends (ha : Arc W C l) (hb : Arc W C r) :
    (start l = start r ∨ start l = finish r) ∧
    (finish l = start r ∨ finish l = finish r) := by
  obtain ⟨hs,hf⟩ := RouteAreas.endpoints (RouteAreas.trace_nonempty ha.toTrace)
  have aux (u : Vertex) (hu : u ∈ l) (hn : ¬interior W u) :
      u = start r ∨ u = finish r := by
    rcases RouteAreas.vertex_cases hb (same_vertices ha.toTrace hb.toTrace hu) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn h).elim
  exact ⟨aux _ hs ha.first,aux _ hf ha.last⟩

theorem loop_not_arc (hl : Loop W C l) (ha : Arc W C r) : False :=
  ha.first (hl.inside _ (same_vertices ha.toTrace hl.toTrace
    (RouteAreas.endpoints (RouteAreas.trace_nonempty ha.toTrace)).1))

theorem Eligible.change_trace (h : Eligible W C l) (hr : Loop W C r ∨ Arc W C r) :
    Eligible W C r := by
  rcases h with ⟨hl,hk⟩|⟨ha,hk,ho⟩
  · exact Or.inl ⟨hr.resolve_right (loop_not_arc hl),hk⟩
  · have hb := hr.resolve_left (fun hl => loop_not_arc hl ha)
    obtain ⟨hs,hf⟩ := arc_ends ha hb
    refine Or.inr ⟨hb,hk,?_⟩
    rcases ho with ho|ho
    · rcases hs with e|e
      · exact Or.inl (e ▸ ho)
      · exact Or.inr (e ▸ ho)
    · rcases hf with e|e
      · exact Or.inl (e ▸ ho)
      · exact Or.inr (e ▸ ho)

theorem Eligible.same_axis (hl : Eligible W C l) (hr : Eligible W C r)
    (f : Vertex → ℤ) (he : f (start l) = f (finish l)) :
    f (start r) = f (finish r) := by
  rcases hr with ⟨h,_⟩|⟨h,_⟩
  · rw [h.closed]
  rcases hl with ⟨hl,_⟩|⟨hl,_⟩
  · exact (loop_not_arc hl h).elim
  obtain ⟨hs,hf⟩ := arc_ends h hl
  rcases hs with hs|hs <;> rcases hf with hf|hf <;> rw [hs,hf] <;> first
    | rfl
    | exact he
    | exact he.symm

private theorem cross_equiv {e : Edge} {s t u v : ℤ}
    (h : Across C e (s-t)) (h' : Across C e (u-v))
    (hs : -1 ≤ s ∧ s ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    (s = 0 ↔ u = 0) ↔ (t = 0 ↔ v = 0) := by
  by_cases he : e ∈ C <;> simp [Across,he] at h h' <;> omega

/-- Along lines parallel to the common closing segment, only edges of
the contour toggle the zero/nonzero winding indicator. Negative coordinates
are outside the active slice, furnishing a common initial value. -/
theorem Eligible.wind_zero (hl : Eligible (active V I a) C l)
    (hr : Eligible (active V I a) C r) (h : Slice ℓ V I a) (x y : ℕ) :
    wind l x y = 0 ↔ wind r x y = 0 := by
  have hcl := hl.boundary h
  have hcr := hr.boundary h
  have ul := unit_wind hl.contour hl.trace hcl.straight
  have ur := unit_wind hr.contour hr.trace hcr.straight
  have init (i j : ℤ) (hn : i < 0 ∨ j < 0) : wind l i j = 0 ↔ wind r i j = 0 := by
    have hz : ¬cell (active V I a) (i,j) := by simp only [cell]; omega
    exact iff_of_true (Classical.byContradiction fun he => hz (RouteAreas.active_of_wind
      hl.trace hl.contour.shared hcl he)) (Classical.byContradiction fun he =>
        hz (RouteAreas.active_of_wind hr.trace hr.contour.shared hcr he))
  rcases hcl.straight with ⟨he,_⟩|⟨he,_⟩
  · have he' := hl.same_axis hr Prod.snd he
    have step (i j : ℤ) :=
      cross_equiv (across_vertical (i := i) (j := j) hl.trace hcl.straight (Or.inr he))
        (across_vertical hr.trace hcr.straight (Or.inr he')) (ul _ _) (ul _ _) (ur _ _) (ur _ _)
    induction x with
    | zero => exact (step 0 y).mp (init _ _ (Or.inl (by decide)))
    | succ x ih => rw [Nat.cast_succ,← step,add_sub_cancel_right]; exact ih
  · have he' := hl.same_axis hr Prod.fst he
    have step (i j : ℤ) :=
      cross_equiv (across_horizontal (i := i) (j := j) hl.trace hcl.straight (Or.inr he))
        (across_horizontal hr.trace hcr.straight (Or.inr he')) (ul _ _) (ul _ _) (ur _ _) (ur _ _)
    induction y with
    | zero => exact (step x 0).mpr (init _ _ (Or.inr (by decide)))
    | succ y ih => rw [Nat.cast_succ,step,add_sub_cancel_right]; exact ih

theorem Eligible.enclosed_eq (hl : Eligible (active V I a) C l)
    (hr : Eligible (active V I a) C r) (h : Slice ℓ V I a) :
    enclosed (active V I a) l = enclosed (active V I a) r := by
  classical
  ext u
  simp only [enclosed,Winding.level,mem_filter]
  exact and_congr_right fun _ => not_congr (hl.wind_zero hr h _ _)

theorem Eligible.area_eq (hl : Eligible (active V I a) C l)
    (hr : Eligible (active V I a) C r) (h : Slice ℓ V I a) :
    |(area l : ℝ)| = |(area r : ℝ)| := by
  rw [← hl.physical_area h,← hr.physical_area h,hl.enclosed_eq hr h]

end
end Paper.RouteContour
