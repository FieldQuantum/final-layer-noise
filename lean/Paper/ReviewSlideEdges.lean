import Paper.ReviewSlidePlan

/-!
# Time order of the active circuit on all rectangles
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

variable {L d K r : ℕ}

open Paper.ShellCut (imagePart localList)
namespace Plan

variable (P : Plan L d K r)

theorem index_mem {k : Idx L d} : k ∈ P.indices ↔ k ∈ P.retained := by
  simp [indices]

def activeList : List (P.Wire × P.Wire) :=
  P.indices.attach.map fun k =>
    have h := P.endpoints k.1 (P.index_mem.mp k.2)
    (⟨((circuitEdges L d).get k.1).1,h.1⟩,⟨((circuitEdges L d).get k.1).2,h.2⟩)

theorem active_length : P.activeList.length = P.indices.length := by simp [activeList]

theorem active_proper : ∀ e ∈ P.activeList, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
  exact fun h => (edges_proper (σ := standard) (L := L) (d := d)
    (List.get_mem (circuitEdges L d) k.1)).1 (congrArg Subtype.val h)

theorem active_touch (v : P.Wire) : (touchingIndices P.activeList v).Nonempty := by
  obtain ⟨_, k, hkG, hktouch⟩ := mem_filter.mp v.2
  obtain ⟨idx,hidx⟩ := List.get_of_mem (P.index_mem.mpr hkG)
  refine ⟨⟨idx.1,P.active_length.symm ▸ idx.2⟩, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have hget : P.activeList.get ⟨idx.1,P.active_length.symm ▸ idx.2⟩ =
      (⟨((circuitEdges L d).get k).1,(P.endpoints k hkG).1⟩,
       ⟨((circuitEdges L d).get k).2,(P.endpoints k hkG).2⟩) := by
    simp only [activeList, List.get_eq_getElem, List.getElem_map, List.getElem_attach]
    apply Prod.ext
    · apply Subtype.ext; exact congrArg (fun x => ((circuitEdges L d).get x).1) hidx
    · apply Subtype.ext; exact congrArg (fun x => ((circuitEdges L d).get x).2) hidx
  rw [hget]
  exact hktouch.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

def edge (h : Nonempty P.Wire) (j : ℕ) : P.Wire × P.Wire :=
  if hj : j < P.activeList.length then
    P.activeList.get ⟨P.activeList.length - 1 - j, by omega⟩
  else (Classical.choice h, Classical.choice h)

variable (h : Nonempty P.Wire)

theorem edge_proper (j : ℕ) (hj : j < P.activeList.length) :
    (P.edge h j).1 ≠ (P.edge h j).2 := by
  rw [edge, dif_pos hj]
  exact P.active_proper _ (List.get_mem _ _)

theorem edge_val (j : ℕ) (hj : j < P.indices.length) :
    let k := P.indices.get ⟨P.indices.length - 1 - j, by omega⟩
    (P.edge h j).1.1 = ((circuitEdges L d).get k).1 ∧
    (P.edge h j).2.1 = ((circuitEdges L d).get k).2 := by
  have hj' : j < P.activeList.length := P.active_length.symm ▸ hj
  rw [edge,dif_pos hj']
  simp only [activeList, List.get_eq_getElem, List.getElem_map,
    List.getElem_attach, List.length_map, List.length_attach]
  exact ⟨trivial,trivial⟩

theorem inside (j : ℕ) (hj : j < P.activeList.length) :
    P.tag (P.edge h j).1 = P.tag (P.edge h j).2 := by
  rw [P.active_length] at hj
  let k := P.indices.get ⟨P.indices.length - 1 - j, by omega⟩
  have hk : k ∈ P.retained := P.index_mem.mp (List.get_mem _ _)
  obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
  obtain ⟨h₁,h₂⟩ := P.edge_val h j hj
  rw [(P.tag_eq _ i).mpr (h₁.symm ▸ hi.1), (P.tag_eq _ i).mpr (h₂.symm ▸ hi.2.1)]

theorem ordered (i : Fin r) :
    localList P.tag P.point (P.edge h) P.activeList.length i = (P.box i).sequence := by
  have he := heisEdgeList_filter_eq (d := d) (fun j => (P.box j).sites)
    (fun j => (P.box j).allowed) P.disj i
  unfold localList
  rw [P.active_length]
  refine Eq.trans ?_ he
  apply List.filterMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  obtain ⟨h₁,h₂⟩ := P.edge_val h j hj'
  change _ = if hj : j < P.indices.length then
    let e := (circuitEdges L d).get (P.indices.get ⟨P.indices.length - 1 - j, by omega⟩)
    if e.1 ∈ (P.box i).sites then some (siteToPoint e.1, siteToPoint e.2) else none
    else none
  rw [dif_pos hj']
  unfold point
  simp only [P.tag_eq, h₁, h₂]

theorem cone_reach (A : Set P.Wire) (y : P.Wire)
    (hy : y ∈ cone (fun j => {P.edge h j}) A P.activeList.length) :
    ∃ x ∈ A, ptDist (P.point x) (P.point y) ≤ d := by
  rw [P.active_length] at hy
  refine heisCone_dist_le_d P.retained P.point (P.edge h) P.indices rfl ?_ ?_ A y hy
  · intro j hj
    obtain ⟨h₁,h₂⟩ := P.edge_val h j hj
    exact ⟨congrArg siteToPoint h₁,congrArg siteToPoint h₂⟩
  · intro j₁ j₂ hj₁ hj₂ hne hlay
    obtain ⟨ha₁,ha₂⟩ := P.edge_val h j₁ hj₁
    obtain ⟨hb₁,hb₂⟩ := P.edge_val h j₂ hj₂
    have hnd : P.indices.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
    have hne' : P.indices.get ⟨P.indices.length - 1 - j₁, by omega⟩ ≠
        P.indices.get ⟨P.indices.length - 1 - j₂, by omega⟩ := by
      intro he
      have he' := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd he)
      dsimp only at he'
      omega
    obtain ⟨p,q,s,t⟩ := same_layer_disjoint hne' hlay
    exact ⟨fun hz => p (ha₁.symm.trans ((congrArg Subtype.val hz).trans hb₁)),
      fun hz => q (ha₁.symm.trans ((congrArg Subtype.val hz).trans hb₂)),
      fun hz => s (ha₂.symm.trans ((congrArg Subtype.val hz).trans hb₁)),
      fun hz => t (ha₂.symm.trans ((congrArg Subtype.val hz).trans hb₂))⟩

end Plan

end
end Paper.ReviewSlide
