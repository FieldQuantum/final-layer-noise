import Paper.ShellCutSpeed
import Paper.ShellCutFlow

/-!
# Reindexing the physical retained gates

A rectangle's subsequence in the joint Heisenberg list is exactly the
backward list defining its history weight. The proof counts gate
occurrences by time, so repeated edges in different periods remain
distinct occurrences.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.LocalGeometry
open Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L d ℓ r : ℕ}

/-- Time tags distinguish repeated occurrences of one physical edge. -/
theorem timed_eq (σ : ℕ → Fin 4) (L d : ℕ) :
    timedEdges σ L d = (List.finRange (edges σ L d).length).map fun k =>
      (layerOf σ L d k, (edges σ L d).get k) := by
  refine List.ext_getElem (by simp [timedEdges_length]) fun j _ hj2 => ?_
  simp only [List.getElem_map, List.getElem_finRange]
  have h := timedEdges_get_eq σ L d ⟨j, by simpa using hj2⟩
  simpa [List.get_eq_getElem] using h

theorem index_exists {σ : ℕ → Fin 4} {t : ℕ} (ht : t < d)
    {e : Site L × Site L} (he : e ∈ matchingEdges L (σ t)) :
    ∃ k : Index σ L d, layerOf σ L d k = t ∧ (edges σ L d).get k = e := by
  have hm : (t,e) ∈ timedEdges σ L d :=
    List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_map.mpr ⟨e,he,rfl⟩⟩
  rw [timed_eq] at hm
  obtain ⟨k,_,hx⟩ := List.mem_map.mp hm
  exact ⟨k, Prod.mk.inj hx⟩

namespace Family
variable (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)


def tag (x : (F.cut σ hw).Wire) : Fin r :=
  (mem_biUnion.mp (show x.1 ∈ F.regions from (mem_filter.mp x.2).1)).choose

theorem tagged (x : (F.cut σ hw).Wire) : (F.cut σ hw).point x ∈ (F.V (F.tag σ hw x)).sites :=
  mem_physical.mp (mem_biUnion.mp (show x.1 ∈ F.regions from (mem_filter.mp x.2).1)).choose_spec.2

theorem tag_eq (x : (F.cut σ hw).Wire) (i : Fin r) :
    F.tag σ hw x = i ↔ (F.cut σ hw).point x ∈ (F.V i).sites :=
  ⟨fun h => h ▸ F.tagged σ hw x, F.unique (F.tagged σ hw x)⟩

theorem edge_inside (h : Nonempty (F.cut σ hw).Wire) (j : ℕ) (hj : j < (F.cut σ hw).activeList.length) :
    F.tag σ hw ((F.cut σ hw).edge h j).1 = F.tag σ hw ((F.cut σ hw).edge h j).2 := by
  rw [Cut.active_length] at hj
  obtain ⟨h₁,h₂⟩ := (F.cut σ hw).edge_val h j hj
  obtain ⟨i,hi⟩ := (mem_filter.mp ((F.cut σ hw).rev_retained j hj)).2
  refine ((F.tag_eq σ hw _ i).mpr ?_).trans ((F.tag_eq σ hw _ i).mpr ?_).symm
  · unfold Cut.point
    rw [h₁]
    exact hi.inside.1
  · unfold Cut.point
    rw [h₂]
    exact hi.inside.2

def projected (i : Fin r) (k : Index σ L d) : Option Edge :=
  let e := (edges σ L d).get k
  if siteToPoint e.1 ∈ (F.V i).sites then some (siteToPoint e.1, siteToPoint e.2) else none

theorem projected_order (i : Fin r) :
    (F.cut σ hw).indices.filterMap (F.projected σ i) =
      (List.range d).flatMap (layers σ L d (F.V i) (F.I i)) := by
  let g : ℕ × (Site L × Site L) → Option Edge := fun ⟨t,e⟩ =>
    if Kept σ d (F.V i) (F.I i) t e then some (siteToPoint e.1,siteToPoint e.2) else none
  have hproj : (F.cut σ hw).indices.filterMap (F.projected σ i) =
      (timedEdges σ L d).filterMap g := by
    rw [timed_eq, List.filterMap_map, Cut.indices, List.filterMap_filter]
    refine congrArg (fun f => (List.finRange (edges σ L d).length).filterMap f) ?_
    funext k
    simp only [Function.comp_apply, projected, g]
    by_cases hG : Kept σ d (F.V i) (F.I i) (layerOf σ L d k) ((edges σ L d).get k)
    · have hk : k ∈ (F.cut σ hw).retained := mem_filter.mpr ⟨mem_univ _,i,hG⟩
      have hin := hG.inside.1
      simp only [List.get_eq_getElem] at hG hin ⊢
      simp [hk,hG,hin]
    · by_cases hk : k ∈ (F.cut σ hw).retained
      · obtain ⟨j,hj⟩ := (mem_filter.mp hk).2
        have hout : siteToPoint ((edges σ L d).get k).1 ∉ (F.V i).sites := by
          intro hin
          have hij := F.unique hin hj.inside.1
          subst j
          exact hG hj
        simp only [List.get_eq_getElem] at hG hout ⊢
        simp [hk,hG,hout]
      · simp only [List.get_eq_getElem] at hG ⊢
        simp [hk,hG]
  rw [hproj]
  unfold timedEdges layers
  rw [List.filterMap_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun t _ => ?_)
  rw [List.filterMap_map]
  induction matchingEdges L (σ t) with
  | nil => rfl
  | cons e es ih =>
    by_cases he : Kept σ d (F.V i) (F.I i) t e <;>
      simp [Function.comp_def, g, he] at ih ⊢ <;> exact ih

theorem localList_eq (h : Nonempty (F.cut σ hw).Wire) (i : Fin r) :
    localList (F.tag σ hw) (F.cut σ hw).point ((F.cut σ hw).edge h) (F.cut σ hw).activeList.length i =
    backward σ L d (F.V i) (F.I i) := by
  unfold localList backward
  rw [← F.projected_order σ hw i, Cut.active_length]
  let t := (F.cut σ hw).indices.length
  have hrange : List.range t = (List.finRange t).map Fin.val := by
    refine List.ext_getElem (by simp) fun _ _ _ => by simp
  have hrev : (F.cut σ hw).indices.reverse =
      (List.finRange t).map fun j => (F.cut σ hw).indices.get ⟨t - 1 - j.1, by omega⟩ := by
    refine List.ext_getElem (by simp [t]) fun j _ _ => ?_
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.get_eq_getElem]
    rfl
  rw [← List.filterMap_reverse, hrev, List.filterMap_map, hrange, List.filterMap_map]
  refine congrArg (fun f => (List.finRange t).filterMap f) ?_
  funext j
  obtain ⟨h₁,h₂⟩ := (F.cut σ hw).edge_val h j.1 j.2
  simp only [Function.comp_apply, projected, F.tag_eq σ hw, Cut.point, h₁, h₂, t]

end Family

end
end Paper.ShellCut
