import Paper.ReviewSlideEdges

/-!
# Exact Heisenberg projector invariance under all inserted terminal gates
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

namespace Cut
variable {V : Type} [DecidableEq V]

abbrev Circuit (V : Type) := List (V × V × Gate EdgeSpace)

def pull (gs : Circuit V) (R : Finset V) (z : ↥R → Bool) (ψ : State V) :=
  applyGateListInv gs (projectState R z (applyGateList gs ψ))

theorem pull_cons (gs : Circuit V) (R : Finset V) (z : ↥R → Bool) (ψ : State V)
    (e : V × V) (U : Gate EdgeSpace) :
    pull ((e.1,e.2,U)::gs) R z ψ = applyGate e (star U) (pull gs R z (applyGate e U ψ)) := by
  simp [pull,applyGateListInv,applyGateList,List.foldl_append]

theorem outside_pull (gs : Circuit V) (R : Finset V) (z : ↥R → Bool)
    {e : V × V} (he : e.1 ∉ R ∧ e.2 ∉ R)
    (hg : ∀ g ∈ gs, e.1 ≠ g.1 ∧ e.1 ≠ g.2.1 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2.1)
    (U : Gate EdgeSpace) (ψ : State V) :
    pull gs R z (applyGate e U ψ) = applyGate e U (pull gs R z ψ) := by
  unfold pull
  rw [applyGateList_comm_gate gs hg,← applyGate_projectState_comm he.1 he.2]
  apply applyGateList_comm_gate
  intro g h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact hg a (List.mem_reverse.mp ha)

variable {L d K r : ℕ}

abbrev Location (L d : ℕ) := Fin (circuitEdges L d).length

abbrev bond (k : Location L d) := (circuitEdges L d).get k

def ancestor (A : Finset (Site L)) (k : Location L d) :=
  ∃ a ∈ A, ∃ x, (x = (bond k).1 ∨ x = (bond k).2) ∧
    CausalPath L d (gateLayer L d k + 1) x d a

theorem outside {A : Finset (Site L)} {k : Location L d} (hk : ¬ ancestor A k) :
    (bond k).1 ∉ A ∧ (bond k).2 ∉ A := by
  have ht : gateLayer L d k + 1 ≤ d := (gateLayer_spec L d k).1
  exact ⟨fun hh => hk ⟨_,hh,_,Or.inl rfl,causalPath_stay_le ht _⟩,
    fun hh => hk ⟨_,hh,_,Or.inr rfl,causalPath_stay_le ht _⟩⟩

theorem precursor {A : Finset (Site L)} {i j : Location L d}
    (hlt : i < j) (hi : ¬ ancestor A i) (hj : ancestor A j) :
    (bond i).1 ≠ (bond j).1 ∧ (bond i).1 ≠ (bond j).2 ∧
      (bond i).2 ≠ (bond j).1 ∧ (bond i).2 ≠ (bond j).2 := by
  rcases (gateLayer_mono hlt.le).eq_or_lt with he | ht
  · exact same_layer_disjoint hlt.ne he
  obtain ⟨a,ha,y,hy,hp⟩ := hj
  have hm := (gateLayer_spec L d j).2
  have hstep (x : Site L) (hx : x = (bond j).1 ∨ x = (bond j).2) :
      CausalPath L d (gateLayer L d i + 1) x (gateLayer L d j + 1) y := by
    have hstay : CausalPath L d (gateLayer L d i + 1) x (gateLayer L d j) x :=
      causalPath_stay_le ht x
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact CausalPath.stay hstay
    · exact CausalPath.cross hstay (Or.inl hm)
    · exact CausalPath.cross hstay (Or.inr hm)
    · exact CausalPath.stay hstay
  have hf (x : Site L) (hx : x = (bond i).1 ∨ x = (bond i).2)
      (hx' : x = (bond j).1 ∨ x = (bond j).2) : False :=
    hi ⟨a,ha,x,hx,causalPath_trans (hstep x hx') hp⟩
  exact ⟨fun he => hf _ (Or.inl rfl) (Or.inl he),fun he => hf _ (Or.inl rfl) (Or.inr he),
    fun he => hf _ (Or.inr rfl) (Or.inl he),fun he => hf _ (Or.inr rfl) (Or.inr he)⟩

def gates (ks : List (Location L d)) (U : Location L d → Gate EdgeSpace) :
    Circuit (Site L) := ks.map fun k => ((bond k).1,(bond k).2,U k)

def selected (ks : List (Location L d)) (A : Finset (Site L)) :=
  ks.filter fun k => decide (ancestor A k)

theorem cancellation (ks : List (Location L d)) (ho : ks.Pairwise (· < ·))
    (U : Location L d → Gate EdgeSpace) {A R : Finset (Site L)} (hr : R ⊆ A)
    (z : ↥R → Bool) :
    pull (gates ks U) R z = pull (gates (selected ks A) U) R z := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ⟨hlt,hord⟩ := List.pairwise_cons.mp ho
    funext ψ
    change pull (((bond k).1,(bond k).2,U k)::gates ks U) R z ψ = _
    rw [pull_cons,ih hord]
    by_cases hk : ancestor A k
    · rw [show selected (k::ks) A = k::selected ks A by simp [selected,hk]]
      exact (pull_cons (gates (selected ks A) U) R z ψ (bond k) (U k)).symm
    rw [show selected (k::ks) A = selected ks A by simp [selected,hk]]
    have he := outside hk
    have hR : (bond k).1 ∉ R ∧ (bond k).2 ∉ R :=
      ⟨fun h => he.1 (hr h),fun h => he.2 (hr h)⟩
    have hg : ∀ g ∈ gates (selected ks A) U, (bond k).1 ≠ g.1 ∧
        (bond k).1 ≠ g.2.1 ∧ (bond k).2 ≠ g.1 ∧ (bond k).2 ≠ g.2.1 := by
      intro g h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      obtain ⟨hmem,hanc⟩ := List.mem_filter.mp hj
      exact precursor (hlt j hmem) hk (of_decide_eq_true hanc)
    rw [outside_pull _ _ _ hR hg,applyGate_star_mul
      (circuitEdges_proper (List.get_mem (circuitEdges L d) k)).1]

theorem inserted (P : Plan L d K r) (U W : Location L d → Gate EdgeSpace)
    {A R : Finset (Site L)} (hr : R ⊆ A)
    (hw : ∀ k ∈ P.indices, ancestor A k → W k = U k)
    (z : ↥R → Bool) :
    pull (gates P.indices W) R z = pull (gates (selected P.indices A) U) R z := by
  have ho : P.indices.Pairwise (· < ·) := List.Pairwise.filter _ (by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
  rw [cancellation _ ho W hr]
  have he : gates (selected P.indices A) W = gates (selected P.indices A) U := by
    refine List.map_congr_left fun k hk => ?_
    exact congrArg (fun Q => ((bond k).1,(bond k).2,Q))
      (hw k (List.mem_filter.mp hk).1 (of_decide_eq_true (List.mem_filter.mp hk).2))
  rw [he]

end Cut

end
end Paper.ReviewSlide
