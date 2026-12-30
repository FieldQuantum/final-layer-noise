import Paper.RouteDualFrontier
import Paper.RouteDualCurve

/-!
# SM 1364–1369. The dual traversal on the real complementary faces

The two endpoint maps now have a direct topological characterization.
The two open parts of each drawn dual edge lie in their respective
components. Cutting the cycle at its exterior visit makes every shared
component in the resulting open traversal bounded.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
open scoped Classical
noncomputable section

variable {n : ℕ} {V A B : Finset Point} {e : Edge} {q r : Face} {a b p : Point}
  {l : List Edge}

/-- The full primal edge is on the boundary of its adjacent component,
and only those components give dual incidences. -/
theorem component_incidence (hv : V ⊆ grid n) (he : e ∈ cut n V) (q : Face) :
    Inc (ends n V) e q ↔ valid n V q ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, RouteBond.segment e.1 e.2 t ∈
        frontier (connectedComponentIn {w | ¬OnGrid n V w} (center q)) := by
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv he
  have h := edge_frontier_iff hv hx hy (.inl ⟨hn,hs⟩) q
  simp only [Inc,cut_faces he] at h
  exact h.trans (and_congr_right fun hf => by rw [center_component hv hf])

private theorem before (c : I) : IsPreconnected (Set.Iio c) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' Set.Iio c = Set.Ico (0:ℝ) c.val := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨s.2.1,hs⟩
    exact fun s hs => ⟨⟨s,hs.1,hs.2.le.trans c.2.2⟩,hs.2,rfl⟩
  rw [he]
  exact isPreconnected_Ico

private theorem after (c : I) : IsPreconnected (Set.Ioi c) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' Set.Ioi c = Set.Ioc c.val (1:ℝ) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨hs,s.2.2⟩
    exact fun s hs => ⟨⟨s,c.2.1.trans hs.1.le,hs.2⟩,hs.1,rfl⟩
  rw [he]
  exact isPreconnected_Ioc

/-- A path from one dual vertex to the next lies in the first
complementary component until its crossing and in the second after it. -/
theorem DrawEdge.component_halves {γ : Path (center q) (center r)}
    (h : DrawEdge n V e γ) :
    (∀ t < half, γ t ∈ connectedComponentIn {w | ¬OnGrid n V w} (center q)) ∧
    (∀ t > half, γ t ∈ connectedComponentIn {w | ¬OnGrid n V w} (center r)) := by
  constructor
  · have hsub : γ '' Set.Iio half ⊆ {w | ¬OnGrid n V w} := by
      rintro _ ⟨s,hs,rfl⟩ hh
      exact (show s < half from hs).ne (h.only _ hh)
    have hc := ((before half).image γ γ.continuous.continuousOn).subset_connectedComponentIn
      ⟨0,show (0:ℝ) < 1/2 by norm_num,γ.source⟩ hsub
    exact fun t ht => hc ⟨t,ht,rfl⟩
  · have hsub : γ '' Set.Ioi half ⊆ {w | ¬OnGrid n V w} := by
      rintro _ ⟨s,hs,rfl⟩ hh
      exact (show half < s from hs).ne (h.only _ hh).symm
    have hc := ((after half).image γ γ.continuous.continuousOn).subset_connectedComponentIn
      ⟨1,show (1:ℝ)/2 < 1 by norm_num,γ.target⟩ hsub
    exact fun t ht => hc ⟨t,ht,rfl⟩

/-- Simultaneously choose an edge for every cut label. The two
faces are distinct even if other edges have the same two ends. -/
theorem draw_all_edges (hv : V ⊆ grid n) :
    ∃ δ : ∀ e : ↥(cut n V), Path (center (ends n V e.val).1) (center (ends n V e.val).2),
      ∀ e : ↥(cut n V),
        let u := (ends n V e.val).1
        let v := (ends n V e.val).2
        valid n V u ∧ valid n V v ∧ u ≠ v ∧ DrawEdge n V e.val (δ e) ∧
          (∀ t < half, δ e t ∈ region n u) ∧ (∀ t > half, δ e t ∈ region n v) := by
  have h (e : ↥(cut n V)) :
      ∃ γ : Path (center (ends n V e.val).1) (center (ends n V e.val).2),
        DrawEdge n V e.val γ :=
    draw_step (half_edge hv e.property) (.inl ⟨rfl,rfl⟩)
  choose δ hδ using h
  refine ⟨δ,fun e => ?_⟩
  have hu := ((component_incidence hv e.property _).mp (.inl rfl)).1
  have hw := ((component_incidence hv e.property _).mp (.inr rfl)).1
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv e.property
  refine ⟨hu,hw,ends_distinct hx hy hn hs V,hδ e,?_⟩
  rw [← center_component hv hu,← center_component hv hw]
  exact (hδ e).component_halves

theorem shared_component_chain (hv : V ⊆ grid n) (hl : l.toFinset ⊆ cut n V)
    (hc : l.Chain' (fun e f =>
      ∃ q, q ≠ none ∧ Inc (ends n V) e q ∧ Inc (ends n V) f q)) :
    l.Chain' (fun e f =>
      ∃ z, ¬OnGrid n V z ∧
        let U := connectedComponentIn {w | ¬OnGrid n V w} z
        Bornology.IsBounded U ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
          RouteBond.segment e.1 e.2 t ∈ frontier U ∧ RouteBond.segment f.1 f.2 t ∈ frontier U) := by
  refine (List.Chain'.iff_mem.mp hc).imp ?_
  rintro e f ⟨he,hf,q,hq,hi,hj⟩
  obtain ⟨hu,h₁⟩ := (component_incidence hv (hl (List.mem_toFinset.mpr he)) q).mp hi
  obtain ⟨_,h₂⟩ := (component_incidence hv (hl (List.mem_toFinset.mpr hf)) q).mp hj
  refine ⟨center q,region_clear hv hu (center_mem hu),?_,fun t ht => ⟨h₁ t ht,h₂ t ht⟩⟩
  rw [center_component hv hu]
  exact (bounded_region_iff n q).mpr hq

/-- For the two searches of the path-side construction, the same
continuous loop separates the two classes of primal vertices and
reads the marked boundary through bounded complementary components. -/
theorem geometric_boundary (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hp : p ∈ grid n \ A)
    (hm : markedBoundary (grid n) A B) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let W := V.filter fun x => ∃ y ∈ U, side x y
    W ⊆ B ∧ island touch W ∧
    ∃ (start : Face) (l : List Edge) (γ : Path (center start) (center start)) (τ : Edge → I),
      l ≠ [] ∧ l.Nodup ∧ l.toFinset = cut n V ∧ Drawn n V γ l τ ∧
      (∃ D E : Set Plane, IsOpen D ∧ IsOpen E ∧ Disjoint D E ∧ D ∪ E = (Set.range γ)ᶜ ∧
        (∀ x ∈ V, RouteBond.vertex x ∈ D) ∧ (∀ x ∈ grid n \ V, RouteBond.vertex x ∈ E)) ∧
      l.Chain' (fun e f =>
        ∃ z, ¬OnGrid n V z ∧
          let F := connectedComponentIn {w | ¬OnGrid n V w} z
          Bornology.IsBounded F ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
            RouteBond.segment e.1 e.2 t ∈ frontier F ∧ RouteBond.segment f.1 f.2 t ∈ frontier F) ∧
      (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = W := by
  intro U V W
  obtain ⟨hv,_,_,hi,ho,_⟩ := searches ha hs hp
  obtain ⟨hB,hW,start,l,s,γ,τ,_,hne,hn,hl,_,_,_,hc,hγ,ht,he⟩ :=
    path_boundary_curve ha hb hs hab hp hm
  exact ⟨hB,hW,start,l,γ,τ,hne,hn,hl,hγ,hγ.grid_partition hv hi ho hl.le hne,
    shared_component_chain hv hl.le hc,ht,he⟩

end
end Paper.RouteDual
