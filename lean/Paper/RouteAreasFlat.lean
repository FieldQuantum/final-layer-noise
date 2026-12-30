import Paper.RouteAreas
import Paper.ContourShapeCount

/-!
# A physical ordinary arc stays in one half-plane

A straight segment connecting two endpoints alone need not confine the
trace to one side of its extension. At an ordinary endpoint the local
half-plane description is valid throughout the length of the arc.
It covers every vertex, so both ends lie on the reflecting line and
every intermediate vertex lies strictly on the same side of it.
-/

set_option autoImplicit false

namespace Paper.RouteAreas
open ContourSplit ContourShape Finset
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex} {u v : Vertex}
  {b : Bool} {z t : ℤ}

theorem trace_nonempty (h : Trace C l) : l ≠ [] := by
  have := h.two
  rintro rfl
  simp at this

private theorem travel_bounds (f : Vertex → ℤ) (hu : u ∈ l) (hv : v ∈ l) :
    (f u - f v).natAbs ≤ travel f l := by
  have he := endpoints (List.ne_nil_of_mem hu)
  have hs := bounds f he.1
  have hf := bounds f he.2
  have h₁ := bounds f hu
  have h₂ := bounds f hv
  have := twice_span f l
  omega

theorem trace_near (h : Trace C l) (hu : u ∈ l) (hv : v ∈ l) : Near C.card u v := by
  rw [h.card_edges,← travel_eq h.chain]
  exact ⟨(travel_bounds Prod.fst hu hv).trans (Nat.le_add_right ..),
    (travel_bounds Prod.snd hu hv).trans (Nat.le_add_left ..)⟩

private theorem edge_ends (h : 2 ≤ l.length) :
    (∃ x, s(start l,x) ∈ edgeList l) ∧ (∃ y, s(finish l,y) ∈ edgeList l) := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons c t =>
      rw [edgeList_step]
      refine ⟨⟨c,List.mem_cons_self ..⟩,?_⟩
      cases t with
      | nil =>
        refine ⟨a,?_⟩
        rw [Sym2.eq_swap]
        exact List.mem_cons_self ..
      | cons d t =>
        obtain ⟨y,hy⟩ := (ih (by simp)).2
        exact ⟨y,List.mem_cons_of_mem _ hy⟩

theorem endpoint_arms (ha : Arc W C l) :
    (∃ x, Arm W (start l,x)) ∧ (∃ y, Arm W (finish l,y)) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := edge_ends ha.two
  rw [← List.mem_toFinset,ha.support] at hx hy
  exact ⟨⟨x,ha.first,ha.shared hx⟩,⟨y,ha.last,ha.shared hy⟩⟩

theorem vertex_cases (ha : Arc W C l) (hu : u ∈ l) :
    u = start l ∨ u = finish l ∨ interior W u := by
  have h := ha.two
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons c t =>
      rcases List.mem_cons.mp hu with h|h
      · exact Or.inl h
      rw [← List.dropLast_append_getLast (List.cons_ne_nil c t),
        List.getLast_eq_getLastD,List.mem_append,List.mem_singleton] at h
      rcases h with hm|he
      · exact Or.inr (Or.inr (ha.inside _ hm))
      · refine Or.inr (Or.inl ?_)
        rw [finish,List.getLastD_cons,List.getLastD_cons]
        exact he

/-- Both choices allow equality at the two endpoints. -/
def oneSide (b : Bool) (z : ℤ) (l : List Vertex) : Prop :=
  (∀ p ∈ l, axis b p ≤ z) ∨ (∀ p ∈ l, z ≤ axis b p)

private theorem cells (hi : interior W u) (b : Bool) :
    cell W (line b (axis b u) (axis (!b) u)) ∧
      cell W (line b (axis b u - 1) (axis (!b) u)) := by
  cases b
  · exact ⟨hi.1,hi.2.2.2⟩
  · exact ⟨hi.1,hi.2.1⟩

theorem plane_side (ha : Arc W C l) (hp : Plane W b z t C.card) (hu : line b z t ∈ l) :
    axis b (start l) = z ∧ axis b (finish l) = z ∧ oneSide b z l := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := endpoint_arms ha
  have he := endpoints (trace_nonempty ha.toTrace)
  have hs := (hp.arm_dir (trace_near ha.toTrace hu he.1) hx).1
  have hf := (hp.arm_dir (trace_near ha.toTrace hu he.2) hy).1
  refine ⟨hs,hf,?_⟩
  obtain ⟨e,hp⟩ := hp
  have hh (p : Vertex) (hv : p ∈ l) : if e then axis b p ≤ z else z ≤ axis b p := by
    rcases vertex_cases ha hv with rfl|rfl|hi
    · simp [hs]
    · simp [hf]
    have hn := trace_near ha.toTrace hu hv
    have h₁ := hn.coord b
    have h₂ := hn.coord (!b)
    rw [axis_line] at h₁
    rw [axis_other] at h₂
    obtain ⟨hc,hd⟩ := cells hi b
    have ht : BoxNear C.card t (axis (!b) p) := by unfold BoxNear; omega
    have h₃ := (hp _ _ (show BoxNear C.card z (axis b p) by unfold BoxNear; omega) ht).mp hc
    have h₄ := (hp _ _ (show BoxNear C.card z (axis b p - 1) by unfold BoxNear; omega) ht).mp hd
    split_ifs at h₃ h₄ ⊢ <;> omega
  cases e
  · exact Or.inr hh
  · exact Or.inl hh

/-- Either endpoint may be the one which is far from the turns. -/
theorem ordinary_face (ha : Arc W C l)
    (ho : Flat W C.card (start l) ∨ Flat W C.card (finish l)) :
    straight W (start l) (finish l) ∧
      ∃ b z, axis b (start l) = z ∧ axis b (finish l) = z ∧ oneSide b z l := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := endpoint_arms ha
  have he := endpoints (trace_nonempty ha.toTrace)
  have hn := trace_near ha.toTrace he.1 he.2
  rcases ho with h|h
  · refine ⟨(h.agree hn hx hy).2.2,?_⟩
    obtain ⟨b,z,t,hu,hp⟩ := h
    exact ⟨b,z,plane_side ha hp (hu ▸ he.1)⟩
  · refine ⟨(h.agree hn.symm hy hx).symm.2.2,?_⟩
    obtain ⟨b,z,t,hu,hp⟩ := h
    exact ⟨b,z,plane_side ha hp (hu ▸ he.2)⟩

/-- The exceptional directed starts are exactly the ones provisioned
by the slice count. The other case supplies the flat endpoint above. -/
theorem slice_cases {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
    (h : Slice ℓ V I a) (ha : Arc (active V I a) C l) (hk : C.card ≤ 56) :
    ((∃ x, Arm (active V I a) (start l,x) ∧ (start l,x) ∈ exceptional V I a C.card) ∧
      (∃ y, Arm (active V I a) (finish l,y) ∧ (finish l,y) ∈ exceptional V I a C.card)) ∨
      (Flat (active V I a) C.card (start l) ∨ Flat (active V I a) C.card (finish l)) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := endpoint_arms ha
  rcases h.flat_or_exceptional hk hx with hs|hs
  · exact Or.inr (Or.inl hs)
  rcases h.flat_or_exceptional hk hy with hf|hf
  · exact Or.inr (Or.inr hf)
  exact Or.inl ⟨⟨x,hx,hs⟩,⟨y,hy,hf⟩⟩

end Paper.RouteAreas
