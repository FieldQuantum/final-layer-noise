import Paper.RouteDual

/-!
# SM 1366–1369. Drawing the crossing cycle for the two searches

The continuous path and its list of edges use the same ordered walk.
Its intersections with the primal drawing are exactly the prescribed
midpoints. A single pair of disjoint open sides separates all the
inside and outside grid vertices, with the selected cut determined by
the intersections with the drawing.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
open scoped Classical
noncomputable section

variable {n : ℕ} {V A B : Finset Point} {C : Finset Edge} {a b p : Point}

/-- Every simple dual cycle on selected crossings has a continuous
closed realization. It avoids every primal vertex, crosses each selected
edge once with a change of side and avoids every other primal edge.
The ends of a selected edge lie in opposite open sides, so even an
unrestricted continuous path between them meets the curve. -/
theorem closed_curve (hv : V ⊆ grid n) (hC : C ⊆ cut n V)
    (hc : Simple (ends n V) C) :
    ∃ (start : Face) (γ : Path (center start) (center start)) (τ : Edge → I),
      (∀ x ∈ grid n, ∀ t, γ t ≠ RouteBond.vertex x) ∧
      (∀ e ∈ C, Pierces e γ (τ e) ∧
        ∃! t : I, ∃ u ∈ Set.Icc (0 : ℝ) 1, γ t = RouteBond.segment e.1 e.2 u) ∧
      (∀ x ∈ grid n, ∀ y ∈ grid n, augmented V x y → (x,y) ∉ C → (y,x) ∉ C →
        ∀ t : I, ∀ u ∈ Set.Icc (0 : ℝ) 1, γ t ≠ RouteBond.segment x y u) ∧
      (∀ e ∈ C, ∃ U W : Set Plane, IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧
        RouteBond.vertex e.1 ∈ U ∧ RouteBond.vertex e.2 ∈ W ∧ U ∪ W = (Set.range γ)ᶜ) ∧
      (∀ e ∈ C, ∀ η : Path (RouteBond.vertex e.1) (RouteBond.vertex e.2),
        ∃ u v : I, η u = γ v) ∧
      (∀ x y, (x,y) ∈ C → ∀ w : List Point, (∀ z ∈ x :: w, z ∈ grid n) →
        List.Chain' (augmented V) (x :: w) → (x :: w).getLast? = some y →
        ∃ s a b t, x :: w = s ++ a :: b :: t ∧ ∃ u : I, γ u = RouteBond.segment a b (1/2)) := by
  obtain ⟨start,l,s,hw,hne,hn,hl,_,_,_⟩ := hc.rotate none
  have hm : ∀ e ∈ l, e ∈ cut n V := fun e he => hC (hl ▸ List.mem_toFinset.mpr he)
  obtain ⟨γ,τ,hγ⟩ := draw_closed hw hv (fun _ he => half_edge hv he) hne hn hm
  subst C
  refine ⟨start,γ,τ,fun _ hx => hγ.avoids_vertices hv hm hx,?_,?_,?_,?_,?_⟩
  · intro e he
    have h := List.mem_toFinset.mp he
    exact ⟨hγ.crosses e h,hγ.crosses_once hv hm h⟩
  · intro x hx y hy ha h₁ h₂ t u hu
    exact hγ.avoids_uncrossed hv hm hx hy ha (mt List.mem_toFinset.mpr h₁)
      (mt List.mem_toFinset.mpr h₂) t hu
  · exact fun _ he => hγ.opposite_sides hv hm (List.mem_toFinset.mp he)
  · exact fun _ he => hγ.meets_every_path hv hm (List.mem_toFinset.mp he)
  · intro x y he w hi hw' hy
    exact hγ.meets_walk hv hC hc (List.mem_toFinset.mp he) hi hw' hy

/-- One pair of open sets suffices simultaneously for all the grid
vertices. We propagate membership in each set along its connected
side using only edges missed by the curve. -/
theorem Drawn.grid_partition {q : Plane} {γ : Path q q} {l : List Edge} {τ : Edge → I}
    (h : Drawn n V γ l τ) (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) (hl : l.toFinset ⊆ cut n V) (hne : l ≠ []) :
    ∃ U W : Set Plane, IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧ U ∪ W = (Set.range γ)ᶜ ∧
      (∀ x ∈ V, RouteBond.vertex x ∈ U) ∧ (∀ x ∈ grid n \ V, RouteBond.vertex x ∈ W) := by
  have hm : ∀ e ∈ l, e ∈ cut n V := fun _ he => hl (List.mem_toFinset.mpr he)
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil l hne
  obtain ⟨ha,hb,_⟩ := mem_cut.mp (hm _ he)
  obtain ⟨U,W,hu,hw,hd,h₁,h₂,hc⟩ := h.opposite_sides hv hm he
  refine ⟨U,W,hu,hw,hd,hc,?_,?_⟩
  · intro x hx
    have hh := linked_mono ((remaining_inside hl hi).2 _ ha _ hx) hv
    exact (hh _ (h.constant_on_remaining hv hm hu hw hd hc)).mp h₁
  intro x hx
  have hh := linked_mono ((remaining_outside hl ho).2 _ hb _ hx) sdiff_subset
  rw [Set.union_comm] at hc
  exact (hh _ (h.constant_on_remaining hv hm hw hu hd.symm hc)).mp h₂

/-- The specific U, V and W of the manuscript. The edge list below is
both a directed traversal through the actual dual faces and the ordered
list of geometric crossings of one closed path. Its first endpoints,
read in this order, visit exactly the path-facing defect boundary. -/
theorem path_boundary_curve (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hp : p ∈ grid n \ A)
    (hm : markedBoundary (grid n) A B) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let W := V.filter fun x => ∃ y ∈ U, side x y
    W ⊆ B ∧ island touch W ∧
    ∃ (start : Face) (l : List Edge) (s : List Face)
      (γ : Path (center start) (center start)) (τ : Edge → I),
      Walk (ends n V) start l s start ∧ l ≠ [] ∧ l.Nodup ∧ l.toFinset = cut n V ∧
      s.Nodup ∧ none ∉ s.tail ∧ (none = start ∨ none ∉ s) ∧
      l.Chain' (fun e f => ∃ q, q ≠ none ∧ Inc (ends n V) e q ∧ Inc (ends n V) f q) ∧
      Drawn n V γ l τ ∧ (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = W := by
  intro U V W
  obtain ⟨hv,_,_,_,_,_,_,hB,hW,start,l,s,hw,hne,hn,hl,hs',ht,he,hc,ha',hb'⟩ :=
    path_boundary ha hb hs hab hp hm
  have hmem : ∀ e ∈ l, e ∈ cut n V := fun _ h => hl ▸ List.mem_toFinset.mpr h
  obtain ⟨γ,τ,hγ⟩ := draw_closed hw hv (fun _ h => half_edge hv h) hne hn hmem
  exact ⟨hB,hW,start,l,s,γ,τ,hw,hne,hn,hl,hs',ht,he,hc,hγ,ha',hb'⟩

end
end Paper.RouteDual
