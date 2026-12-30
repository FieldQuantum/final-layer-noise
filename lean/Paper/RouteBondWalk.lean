import Paper.RouteBondPath

/-!
# First visits and unavoidable crossings

A grid walk to the deleted component has a first step entering it.
A primal walk between the two endpoints of a selected cut edge has
a step crossing the selected dual cycle.
-/

set_option autoImplicit false

namespace Paper.RouteBond
open Finset FinalLayer

variable {n : ℕ} {U V S : Finset Point} {C : Finset (Point × Point)}
  {E : Point → Point → Prop} {a x y p : Point} {l : List Point}

/-- A walk whose start and finish lie on opposite sides of a set
has a first step entering that set, with the entire prefix outside. -/
theorem first_visit (hx : x ∉ U) (hp : p ∈ U) (hl : (x :: l).getLast? = some p) :
    ∃ s u v t, x :: l = s ++ u :: v :: t ∧ (∀ z ∈ s ++ [u], z ∉ U) ∧ v ∈ U := by
  induction l generalizing x with
  | nil =>
    have h : x = p := Option.some.inj hl
    exact False.elim (hx (h.symm ▸ hp))
  | cons v l ih =>
    by_cases hv : v ∈ U
    · exact ⟨[],x,v,l,rfl,by simpa using hx,hv⟩
    obtain ⟨s,u,w,t,he,ho,hw⟩ := ih hv (List.getLast?_cons_cons.symm.trans hl)
    refine ⟨x :: s,u,w,t,congrArg (List.cons x) he,?_,hw⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    exact ho z hz

private theorem walk_linked (h : List.Chain' E (x :: l))
    (hi : ∀ z ∈ x :: l, z ∈ S) (hl : (x :: l).getLast? = some y) :
    linked E S x y := by
  induction l generalizing x with
  | nil =>
    have he : x = y := Option.some.inj hl
    exact fun _ _ => by rw [he]
  | cons a l ih =>
    obtain ⟨he,h'⟩ := List.chain'_cons.mp h
    have ht := ih h' (fun z hz => hi z (List.mem_cons_of_mem _ hz))
      (List.getLast?_cons_cons.symm.trans hl)
    exact fun f hf => (hf x (hi _ (by simp)) a (hi _ (by simp)) he).trans (ht f hf)

/-- Each remaining side component attaches to the deleted component.
The witness edge comes from the first visit along a simple grid path. -/
theorem component_touches (hu : U ⊆ grid n) (hp : p ∈ U)
    (hx : x ∈ grid n \ U) :
    ∃ u ∈ piece side (grid n \ U) x, ∃ v ∈ U, side u v := by
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨l,h⟩ := simple_path side_symm (ReviewWhole.grid_link hx (hu hp)) (hu hp)
  obtain ⟨s,u,v,t,he,ho,hv⟩ := first_visit hx' hp h.last
  have hc := h.edges
  have hi := h.inside
  rw [he] at hc hi
  obtain ⟨hc,hs,_⟩ := List.chain'_append_cons_cons.mp hc
  have hin : ∀ z ∈ s ++ [u], z ∈ grid n \ U := by
    intro z hz
    refine mem_sdiff.mpr ⟨hi _ ?_,ho z hz⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ hz
    exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hz)))
  have hlink : linked side (grid n \ U) x u := by
    cases s with
    | nil =>
      have hxu := (List.cons.inj he).1
      exact fun _ _ => by rw [hxu]
    | cons a s =>
      have hxa := (List.cons.inj he).1
      rw [hxa]
      exact walk_linked hc hin (List.getLast?_append_cons (a::s) u [])
  exact ⟨u,piece_mem.mpr ⟨hin _ (by simp),hlink⟩,v,hv,hs⟩

/-- A remaining side component lies wholly in one eight-component,
or else it misses that eight-component. -/
theorem component_dichotomy (hx : x ∈ grid n \ U) (a : Point) :
    let D := piece side (grid n \ U) x
    let V := piece touch (grid n \ U) a
    island side D ∧ (D ⊆ V ∨ Disjoint D V) := by
  intro D V
  refine ⟨piece_island side hx,?_⟩
  have h : ∀ y ∈ D, x ∈ V ↔ y ∈ V := fun y hy =>
    (piece_mem.mp hy).2 (fun z => z ∈ V)
      (fun _ hu _ hv he => piece_closed hu hv he.1)
  by_cases hm : x ∈ V
  · exact Or.inl (fun y hy => (h y hy).mp hm)
  exact Or.inr (disjoint_left.mpr (fun y hy hv => hm ((h y hy).mpr hv)))

/-- An arbitrary augmented walk between the endpoints of a crossed
edge contains two successive vertices joined by a crossed edge. -/
theorem crossing_in_walk (hv : V ⊆ grid n) (hc : C ⊆ cut n V)
    (hs : SquareEven n C) (ht : TriangleEven V C) (he : (x,y) ∈ C)
    (hi : ∀ z ∈ x :: l, z ∈ grid n) (hw : List.Chain' (augmented V) (x :: l))
    (hl : (x :: l).getLast? = some y) :
    ∃ s u v t, x :: l = s ++ u :: v :: t ∧ ((u,v) ∈ C ∨ (v,u) ∈ C) := by
  by_contra hn
  apply crossing_separates hv hc hs ht he
  refine walk_linked ?_ hi hl
  apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
  intro u v s t heq
  refine ⟨List.chain'_iff_forall_rel_of_append_cons_cons.mp hw heq, if_neg ?_⟩
  exact fun h => hn ⟨s,u,v,t,heq,h⟩

/-- The exterior is the connected deleted set together with precisely
the remaining side components attached on its exterior side. -/
theorem attached_exterior (hu : U ⊆ grid n) (hi : island side U) (a : Point) :
    island side (grid n \ piece touch (grid n \ U) a) := by
  let V := piece touch (grid n \ U) a
  let S := grid n \ V
  have hu' : U ⊆ S := fun _ h => mem_sdiff.mpr
    ⟨hu h,fun h' => (mem_sdiff.mp (piece_subset h')).2 h⟩
  obtain ⟨p,hp⟩ := hi.1
  have link (x : Point) (hx : x ∈ S) : linked side S x p := by
    by_cases hx' : x ∈ U
    · exact linked_mono (hi.2 _ hx' _ hp) hu'
    have h : x ∈ grid n \ U := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hx'⟩
    have hd := (component_dichotomy h a).2.resolve_left
      (fun hs => (mem_sdiff.mp hx).2 (hs (piece_self h)))
    have hs : piece side (grid n \ U) x ⊆ S := fun z hz =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (piece_subset hz)).1,disjoint_left.mp hd hz⟩
    obtain ⟨u,hux,v,hv,he⟩ := component_touches hu hp h
    have h₁ := linked_mono ((piece_island side h).2 _ (piece_self h) _ hux) hs
    have h₂ := linked_mono (hi.2 _ hv _ hp) hu'
    exact fun f hf => (h₁ f hf).trans ((hf u (hs hux) v (hu' hv) he).trans (h₂ f hf))
  exact ⟨⟨p,hu' hp⟩,fun x hx y hy f hf => (link x hx f hf).trans (link y hy f hf).symm⟩

end Paper.RouteBond
