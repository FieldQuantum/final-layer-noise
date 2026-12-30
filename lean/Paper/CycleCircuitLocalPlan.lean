import Paper.CycleCircuitLocalTwirl
import Paper.ShellCutTwirl

/-!
# The physical cut for a separated family of arbitrary rectangles

The terminal indices are exactly those of the standard circuit
disintegration. Idle sites carry their original qubits on the auxiliary
register, so the construction also permits entangled records.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Local
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

variable {L d r : ℕ}

structure Plan (L d r : ℕ) where
  regime : Regime L d
  box : Fin r → Box L d
  sep : ∀ i j, i ≠ j → ∀ x ∈ (box i).sites, ∀ y ∈ (box j).sites,
    2*d < gridDist x y

namespace Plan

variable (P : Plan L d r)

def region := univ.biUnion fun i => (P.box i).sites

def allowed := univ.biUnion fun i => (P.box i).allowed

abbrev Idx (L d : ℕ) := Fin (circuitEdges L d).length

def retained : Finset (Idx L d) :=
  univ.filter fun k => ∃ i : Fin r,
    inTerminalG (P.box i).sites (P.box i).wall d (gateLayer L d k) ((circuitEdges L d).get k)

def indices := (List.finRange (circuitEdges L d).length).filter fun k => k ∈ P.retained

def touched := P.region.filter fun x => ∃ k ∈ P.retained,
  ((circuitEdges L d).get k).1 = x ∨ ((circuitEdges L d).get k).2 = x

def idle (i : Fin r) := (P.box i).sites \ P.touched

abbrev Wire := {x : Site L // x ∈ P.touched}
abbrev Aux := Config {x : Site L // x ∉ P.touched}

def point (x : P.Wire) : Point := siteToPoint x.1

theorem point_injective : Function.Injective P.point :=
  fun _ _ h => Subtype.ext (siteToPoint_injective L h)

theorem disj (i j : Fin r) (hne : i ≠ j) : Disjoint (P.box i).sites (P.box j).sites := by
  refine disjoint_left.mpr fun x h h' => ?_
  have hd := P.sep i j hne x h x h'
  rw [gridDist_self] at hd
  omega

theorem unique {i j : Fin r} {x : Site L} (hx : x ∈ (P.box i).sites)
    (hy : x ∈ (P.box j).sites) : i = j :=
  Classical.byContradiction fun hne => disjoint_left.mp (P.disj i j hne) hx hy

theorem allowed_sub : P.allowed ⊆ P.region := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,mem_univ _,(P.box i).allowed_sub P.regime hi⟩

theorem contains {i : Fin r} {x : Site L} (hx : x ∈ (P.box i).sites) :
    x ∈ P.region := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

def tag (x : P.Wire) : Fin r := (mem_biUnion.mp (mem_filter.mp x.2).1).choose

theorem tagged (x : P.Wire) : x.1 ∈ (P.box (P.tag x)).sites :=
  (mem_biUnion.mp (mem_filter.mp x.2).1).choose_spec.2

theorem tag_eq (x : P.Wire) (i : Fin r) : P.tag x = i ↔ x.1 ∈ (P.box i).sites :=
  ⟨fun hi => hi ▸ P.tagged x, fun hi => P.unique (P.tagged x) hi⟩

theorem endpoints (k : Idx L d) (hk : k ∈ P.retained) :
    ((circuitEdges L d).get k).1 ∈ P.touched ∧ ((circuitEdges L d).get k).2 ∈ P.touched := by
  obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
  exact ⟨mem_filter.mpr ⟨P.contains hi.1,k,hk,Or.inl rfl⟩,
    mem_filter.mpr ⟨P.contains hi.2.1,k,hk,Or.inr rfl⟩⟩

theorem idle_sub (i : Fin r) : P.idle i ⊆ (P.box i).idleSites := by
  intro x hx
  obtain ⟨hx,hnt⟩ := mem_sdiff.mp hx
  rw [Box.idle_mem]
  refine ⟨hx, fun t ht e he hg => ?_⟩
  have hmem : (t,e) ∈ circuitLayerEdges L d := by
    unfold circuitLayerEdges
    exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_map.mpr ⟨e,he,rfl⟩⟩
  obtain ⟨idx,hidx⟩ := List.get_of_mem hmem
  let k : Idx L d := ⟨idx.val,(circuitLayerEdges_length L d) ▸ idx.isLt⟩
  have hget := circuitLayerEdges_get_eq L d k
  have heq : (⟨k.val,(circuitLayerEdges_length L d).symm ▸ k.isLt⟩ :
      Fin (circuitLayerEdges L d).length) = idx := Fin.ext rfl
  rw [heq,hidx] at hget
  have hl := (Prod.mk.inj hget).1.symm
  have hk := (Prod.mk.inj hget).2.symm
  have hret : k ∈ P.retained := mem_filter.mpr ⟨mem_univ _,i,by rw [hl,hk]; exact hg⟩
  have hends := P.endpoints k hret
  rw [hk] at hends
  exact ⟨fun heq => hnt (heq.symm ▸ hends.1),fun heq => hnt (heq.symm ▸ hends.2)⟩

theorem idle_bound (i : Fin r) : (P.idle i).card ≤ idleBound (P.box i).b d :=
  (card_le_card (P.idle_sub i)).trans ((P.box i).idle_le P.regime)

theorem active_cell {i : Fin r} {u : Point}
    (hu : u ∈ (P.box i).occupied \ (P.box i).art) {x : Site L} (hx : x ∈ cellSites L d u) :
    x ∈ P.touched := by
  obtain ⟨ho,ha⟩ := mem_sdiff.mp hu
  let B := P.box i
  have hd := P.regime.hd
  obtain ⟨k,hg,he⟩ := non_artificial_cell_touched (by omega) P.regime.hN B.hr B.hc
    B.hrM B.hcM B.allowed (B.sub ho) ha hx
  have hr : k ∈ P.retained := mem_filter.mpr ⟨mem_univ _,i,hg⟩
  have hm := P.endpoints k hr
  exact he.elim (fun h => h ▸ hm.1) (fun h => h ▸ hm.2)

theorem wire_nonempty (i : Fin r) : Nonempty P.Wire := by
  let B := P.box i
  have hk := B.positive
  have hb : 2 * (B.occupied ∩ B.art).card ≤ B.occupied.card := B.boundary
  have h : (B.occupied \ B.art).Nonempty := by
    have hf := card_inter_add_card_sdiff B.occupied B.art
    exact card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := h
  have hu' := mem_product.mp (B.sub (mem_sdiff.mp hu).1)
  have hg := grid_mem.mpr ⟨(mem_Icc.mp hu'.1).2.trans_lt B.hrM,
    (mem_Icc.mp hu'.2).2.trans_lt B.hcM⟩
  have hd := P.regime.hd
  have hc : 0 < (cellSites L d u).card := lt_of_lt_of_le (by positivity)
    (cellSites_card_bounds (by omega) P.regime.hN hg).1
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact ⟨⟨x,P.active_cell hu hx⟩⟩

end Plan
end
end Paper.CycleCircuit.Local
