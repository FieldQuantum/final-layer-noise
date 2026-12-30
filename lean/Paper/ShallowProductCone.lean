import Paper.ShallowPackCore
import Paper.AllToAllMoments
import Paper.RoutePackingSupport

/-!
# Backward supports for arbitrary all-to-all schedules

The gate indices are chronological occurrences, so two uses of the same
pair of wires still have different random gate coordinates. We propagate
both the support and dependence on gates through the actual edge list.
-/

set_option autoImplicit false

namespace Paper.ShallowProduct
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.AllToAll
open Paper.ShallowPack
open Paper.RoutePacking (ActsOn pull pull_cons)

noncomputable section

variable {V : Type} [LinearOrder V]

private theorem pull_step (e : V × V) (es : List (V × V)) (U : GateTable (e :: es))
    (O : State V → State V) :
    pull (zipGates (e :: es) U) O =
      pull [(e.1,e.2,U (0 : Fin (es.length + 1)))] (pull (zipGates es (fun k => U k.succ)) O) := by
  have hz : zipGates (e :: es) U = (e.1,e.2,U (0 : Fin (es.length + 1))) :: zipGates es (fun k => U k.succ) := by
    simp only [zipGates,List.length_cons,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    rfl
  rw [hz]
  funext ψ
  rw [pull_cons _ _ e,pull_cons _ _ e]
  rfl

private theorem cancel {e : V × V} {S : Finset V} {O : State V → State V}
    (U : Gate EdgeSpace) (hp : e.1 ≠ e.2) (h : ActsOn S O)
    (ha : e.1 ∉ S) (hb : e.2 ∉ S) :
    pull [(e.1,e.2,U)] O = O := by
  funext ψ
  rw [pull_cons _ _ e]
  change applyGate e (star U) (O (applyGate e U ψ)) = O ψ
  rw [h.gates e U ψ ha hb, applyGate_star_mul hp]

/-- The pullback acts only on the backward set. Two lists of gates which
agree on every occurrence internal to this set have identical pullbacks. -/
theorem pull_local {S : Finset V} {O : State V → State V}
    (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (hO : ActsOn S O)
    (U : GateTable es) :
    ActsOn (backward es S) (pull (zipGates es U) O) ∧
    ∀ W : GateTable es, (∀ k, (es.get k).1 ∈ backward es S →
      (es.get k).2 ∈ backward es S → U k = W k) →
      pull (zipGates es U) O = pull (zipGates es W) O := by
  induction es with
  | nil => exact ⟨hO,fun _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨hs,he⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)) (fun k => U k.succ)
    have inc := subset_step e (backward es S)
    rw [backward,pull_step]
    by_cases ht : e.1 ∈ backward es S ∨ e.2 ∈ backward es S
    · have hab : e.1 ∈ step e (backward es S) ∧ e.2 ∈ step e (backward es S) := by
        simp [step, ht]
      constructor
      · apply hs.pull_inside inc
        intro g hg
        obtain rfl := List.mem_singleton.mp hg
        exact hab
      · intro W hw
        rw [pull_step,he (fun k => W k.succ) (fun k ha hb => hw k.succ (inc ha) (inc hb)),
          hw (0 : Fin (es.length + 1)) hab.1 hab.2]
    · obtain ⟨ha,hb⟩ := not_or.mp ht
      have hn := hp e List.mem_cons_self
      rw [cancel (e := e) _ hn hs ha hb]
      constructor
      · rwa [step, if_neg ht]
      · intro W hw
        rw [pull_step,← he (fun k => W k.succ) (fun k h₁ h₂ => hw k.succ (inc h₁) (inc h₂)),
          cancel (e := e) _ hn hs ha hb]

variable [Fintype V] {d : ℕ} {σ : Schedule V d} {i j : V}

/-- A possibly redundant set of gate coordinates for the marginal at i.
This superset is sufficient because disjoint cones give disjoint keys. -/
def keys (σ : Schedule V d) (i : V) : Finset (Fin (edges σ).length) :=
  univ.filter fun k => ((edges σ).get k).1 ∈ C σ i ∧ ((edges σ).get k).2 ∈ C σ i

theorem keys_disjoint (h : Disjoint (C σ i) (C σ j)) :
    Disjoint (keys σ i) (keys σ j) := by
  refine disjoint_left.mpr fun _ hi hj => ?_
  exact disjoint_left.mp h (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1

/-- The Heisenberg pullback through the gates in a prescribed schedule. -/
def back (σ : Schedule V d) (U : GateTable (edges σ)) := pull (zipGates (edges σ) U)

theorem back_support (U : GateTable (edges σ)) {O : State V → State V}
    (hO : ActsOn {i} O) : ActsOn (C σ i) (back σ U O) :=
  (pull_local _ (proper_edges σ) hO U).1

theorem back_congr {U W : GateTable (edges σ)} {O : State V → State V}
    (hO : ActsOn {i} O) (he : ∀ k ∈ keys σ i, U k = W k) :
    back σ U O = back σ W O :=
  (pull_local _ (proper_edges σ) hO U).2 W fun k ha hb =>
    he k (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)

theorem proper (U : GateTable (edges σ)) : ∀ g ∈ zipGates (edges σ) U, g.1 ≠ g.2.1 := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact proper_edges σ _ (List.get_mem _ k)

theorem back_expectation (U : GateTable (edges σ)) (O : State V → State V) :
    innerState (ketZero V) (back σ U O (ketZero V)) =
      innerState (state (edges σ) U) (O (state (edges σ) U)) :=
  (applyGateList_adjoint _ (proper (σ := σ) U) _ _).symm

end
end Paper.ShallowProduct
