import Paper.RouteSwapTensorTransport

/-!
# A single retained gate assignment on every branch of a purification

The gate reindexing is by occurrence in the list. We commute the cut
coordinate equivalence with updates of individual configuration entries,
then with a two-site gate and with the whole chronological list.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset FinalLayer MeasureTheory Paper.HaarMeasure Paper.Circuit
open Paper.ShellCut Paper.CircuitDisintegration Paper.DepthProof.Conditional
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)

theorem merge_update (x : Config C.Wire) (b : C.Aux) (v : C.Wire) (q : Qubit) :
    C.merge (Function.update x v q) b = Function.update (C.merge x b) v.1 q := by
  funext u
  by_cases hu : u ∈ C.touched
  · simp [Cut.merge,hu,Function.update,Subtype.ext_iff]
  have hne : u ≠ v.1 := fun h => hu (h.symm ▸ v.2)
  simp [Cut.merge,hu,Function.update,hne]

theorem gate_vector (ψ : State (Site L)) (u v : C.Wire) (W : Gate EdgeSpace) (b : C.Aux) :
    applyGate (u,v) W (fun y => vector C ψ y b) =
      fun x => vector C (applyGate (u.1,v.1) W ψ) x b := by
  funext x
  simp only [applyGate,vector,merge_update]
  have h (w : C.Wire) : C.merge x b w.1 = x w := by simp [Cut.merge,w.2]
  rw [h,h]

def physicalGate (g : C.Wire × C.Wire × Gate EdgeSpace) : Site L × Site L × Gate EdgeSpace :=
  (g.1.1,g.2.1.1,g.2.2)

theorem list_vector (ψ : State (Site L)) (gs : List (C.Wire × C.Wire × Gate EdgeSpace))
    (b : C.Aux) :
    applyGateList gs (fun y => vector C ψ y b) =
      fun x => vector C (applyGateList (gs.map (physicalGate C)) ψ) x b := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applyGateList gs (applyGate (g.1,g.2.1) g.2.2 (fun y => vector C ψ y b)) = _
    rw [gate_vector,ih]
    rfl

def occurrence (j : Fin C.activeList.length) : ↥C.retained :=
  let i : Fin C.indices.length := ⟨j.1,C.active_length ▸ j.2⟩
  ⟨C.indices.get i,C.index_mem.mp (List.get_mem _ i)⟩

theorem occurrence_bijective : Function.Bijective (occurrence C) := by
  have hn : C.indices.Nodup := (List.nodup_finRange _).filter _
  constructor
  · intro i j he
    have hv := congrArg Subtype.val he
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp hv)
  intro k
  obtain ⟨j,hj⟩ := List.get_of_mem (C.index_mem.mpr k.2)
  exact ⟨⟨j.1,C.active_length.symm ▸ j.2⟩,Subtype.ext hj⟩

def positions : Fin C.activeList.length ≃ ↥C.retained :=
  Equiv.ofBijective (occurrence C) (occurrence_bijective C)

abbrev Table := Fin C.activeList.length → Gate EdgeSpace

def draw (U : Table C) : Gates C := fun k => U ((positions C).symm k)

theorem haar_draw : MeasurePreserving (draw C)
    (circuitHaar (Fin C.activeList.length)) (circuitHaar ↥C.retained) :=
  measurePreserving_circuitHaar_equiv (positions C)

def gateTable (U : Table C) :=
  (List.finRange C.activeList.length).map fun i =>
    ((C.activeList.get i).1,(C.activeList.get i).2,U i)

theorem gateTable_map (U : Table C) :
    (gateTable C U).map (physicalGate C) =
      C.indices.attach.map fun k =>
        let g := (Paper.CycleCircuit.edges σ L d).get k.1
        (g.1,g.2,draw C U ⟨k.1,C.index_mem.mp k.2⟩) := by
  refine List.ext_getElem (by simp [gateTable,C.active_length]) fun j ha hb => ?_
  have hj : j < C.activeList.length := by simpa [gateTable] using ha
  have h : draw C U (positions C ⟨j,hj⟩) = U ⟨j,hj⟩ :=
    congrArg U ((positions C).symm_apply_apply ⟨j,hj⟩)
  simp only [gateTable,List.getElem_map,List.getElem_finRange,List.getElem_attach,
    physicalGate,List.get_eq_getElem,Cut.activeList]
  exact Prod.ext rfl (Prod.ext rfl h.symm)

/-- Every auxiliary component experiences the same physical circuit, even
after introducing a further coherent ensemble register. -/
theorem gateTable_vector (U : Table C) (ψ : State (Site L)) (b : C.Aux) :
    applyGateList (gateTable C U) (fun y => vector C ψ y b) =
      fun x => vector C (Paper.DepthProof.Conditional.evolve C (draw C U) ψ) x b := by
  rw [list_vector,gateTable_map]
  rfl

end
end Paper.RouteSwapTensor.Transport
