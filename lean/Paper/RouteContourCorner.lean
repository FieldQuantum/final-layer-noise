import Paper.RouteContourFaces
import Paper.RouteContourErase

/-!
# S11. Coincident ends of a boundary arc

The first and last edge are distinct even at the same endpoint. Their
two available arms force precisely three occupied quadrants. Such an
arc cannot be deleted by the short ordinary arc test.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape ContourShape.Corners
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)
open scoped Classical

noncomputable section

variable {W S : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ k : ℕ} {u x : Vertex} {C : Finset Edge} {l : List Vertex} {θ : ℝ}

private theorem last_pair (h : 2 ≤ l.length) : ∃ y, s(finish l,y) ∈ edgeList l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      rw [edgeList_step]
      cases t with
      | nil => exact ⟨a,List.mem_cons.mpr (Or.inl Sym2.eq_swap)⟩
      | cons c t =>
        obtain ⟨y,hy⟩ := ih (by simp)
        exact ⟨y,List.mem_cons_of_mem _ hy⟩

theorem two_arms (ha : Arc W C l) (he : start l = finish l) :
    ∃ x y, x ≠ y ∧ Arm W (start l,x) ∧ Arm W (start l,y) := by
  have ht := ha.two
  cases l with
  | nil => simp at ht
  | cons a t =>
    cases t with
    | nil => simp at ht
    | cons b t =>
      have hs : (edgeList (a :: b :: t)).toFinset ⊆ internal W :=
        ha.support.symm ▸ ha.shared
      have hne := step_ne (List.chain'_cons.mp ha.chain).1
      have ht' : 2 ≤ (b :: t).length := by
        cases t with
        | nil => exact (hne he).elim
        | cons => simp
      obtain ⟨y,hy⟩ := last_pair ht'
      change a = finish (b :: t) at he
      rw [← he] at hy
      have hd := ha.distinct
      rw [edgeList_step,List.nodup_cons] at hd
      rw [edgeList_step,List.toFinset_cons,insert_subset_iff] at hs
      exact ⟨b,y,fun e => hd.1 (e.symm ▸ hy),⟨ha.first,hs.1⟩,
        ⟨ha.first,hs.2 (List.mem_toFinset.mpr hy)⟩⟩

private theorem arm_slot (hx : Arm W (u,x)) :
    ∃ d ∈ Corners.inside (quad W u), rayAt u d = (u,x) := by
  obtain ⟨b,e,z,t,he⟩ := hx.ray_cases
  have hu : u = line b z t := congrArg Prod.fst he
  have hr : rayAt u (b,e) = (u,x) := by rw [he,hu]; simp [rayAt]
  exact ⟨(b,e),arm_iff.mp (hr.symm ▸ hx),hr⟩

theorem coincident (ha : Arc W C l) (he : start l = finish l) :
    occupied W (start l) = 3 ∧ start l ∈ turns W := by
  obtain ⟨x,y,hne,hx,hy⟩ := two_arms ha he
  obtain ⟨d,hd,h₁⟩ := arm_slot hx
  obtain ⟨e,he,h₂⟩ := arm_slot hy
  have hn : d ≠ e := fun heq => hne (congrArg Prod.snd (h₁.symm.trans (heq ▸ h₂)))
  obtain ⟨b,j,z,t,hr⟩ := hx.ray_cases
  have hu : start l = line b z t := congrArg Prod.fst hr
  have hh : occupied W (start l) = 2 ∨ occupied W (start l) = 3 := by
    rw [hu]
    exact occupied_arm (hr ▸ hx)
  have ht : occupied W (start l) = 3 := by
    refine hh.resolve_left fun h => ?_
    have hc := (local_budget (quad W (start l))).2.2.1 (by rw [degree_eq,h])
    have hlt := one_lt_card.mpr ⟨d,hd,e,he,hn⟩
    omega
  exact ⟨ht,is_turn (Or.inr ht)⟩

theorem coincident_corner (ha : Arc (active V I a) C l) (he : start l = finish l) :
    start l ∈ concave V (active V I a) := by
  obtain ⟨hn,ht⟩ := coincident ha he
  exact mem_filter.mpr ⟨turn_in_box ht,hn⟩

theorem Away.not_turn (h : Away W k u) : u ∉ turns W := by
  obtain ⟨_,_,t,rfl,_,hn⟩ := h
  exact hn t (by simp)

theorem coincident_kept (ha : Arc W C l) (he : start l = finish l) (θ : ℝ) :
    ¬Erase W θ C := by
  rintro ⟨r,hr,_⟩
  have hl := hr.change_trace (Or.inr ha)
  have ht := (coincident ha he).2
  rcases hl with ⟨h,_⟩|⟨_,_,ho|ho⟩
  · exact loop_not_arc h ha
  · exact ho.not_turn ht
  · exact ho.not_turn (he ▸ ht)

/-- An already-simple set of walls is recovered unchanged by every
fixed pairing followed by splitting. -/
theorem Runs.singleton {p : Rule} {F : Finset (Finset Edge)}
    (h : Runs W p C F) (hc : Contour W C) : F = {C} := by
  have hf := h.decomposition
  have hall (E) (hE : E ∈ F) : E = C :=
    hc.minimal (hf.subset hE) (hf.contours _ hE).balanced (hf.contours _ hE).nonempty
  obtain ⟨e,he⟩ := hc.nonempty
  rw [← hf.cover] at he
  obtain ⟨D,hD,_⟩ := mem_biUnion.mp he
  have hm : C ∈ F := (hall D hD) ▸ hD
  ext E
  rw [mem_singleton]
  exact ⟨hall E,fun he => he.symm ▸ hm⟩

theorem family_singleton (hc : Contour W (walls W S)) :
    family W S = {walls W S} := (family_runs W S).singleton hc

theorem coincident_singleton
    (ha : Arc (active V I a) (walls (active V I a) S) l)
    (he : start l = finish l) :
    let U := active V I a
    let D := walls U S
    start l ∈ concave V U ∧
    (∀ p, Paired U p D → Runs U p D {D}) ∧ ∀ θ : ℝ, keep U θ S = {D} := by
  have hc : Contour (active V I a) (walls (active V I a) S) := ⟨_,Or.inr ha⟩
  refine ⟨coincident_corner ha he,?_,?_⟩
  · intro p hp
    obtain ⟨F,hf⟩ := hp.runs
    exact hf.singleton hc ▸ hf
  · intro θ
    rw [keep,family_singleton hc]
    exact filter_eq_self.mpr fun C hC => (mem_singleton.mp hC).symm ▸ coincident_kept ha he θ

end
end Paper.RouteContour
