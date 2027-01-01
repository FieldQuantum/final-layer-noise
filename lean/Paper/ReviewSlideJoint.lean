import Paper.ReviewSlideReorder
import Paper.ReviewSlideConditional

/-!
# Pointwise physical probabilities for a common exterior and the completed terminal schedule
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
open Matrix Paper.DepthProof.Moment Paper.AllToAll
open scoped ComplexOrder

variable {V : Type} [DecidableEq V] [Fintype V]

def combined (E : Finset V) (e : ↥E → Bool) (R : Finset V) (r : ↥R → Bool)
    (x : ↥(R ∪ E)) : Bool :=
  if h : x.val ∈ R then r ⟨x.val,h⟩ else e ⟨x.val,(mem_union.mp x.2).resolve_left h⟩

theorem joint_weight {E R : Finset V} (e : ↥E → Bool) (r : ↥R → Bool)
    (h : Disjoint E R) (ψ : State V) :
    joint E e R r ψ = weight (R ∪ E) (combined E e R r) ψ := by
  rw [weight_born,joint]
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨he,hr⟩ v
    unfold combined
    split_ifs with hv
    · exact hr ⟨_,hv⟩
    · exact he ⟨_,(mem_union.mp v.2).resolve_left hv⟩
  intro hh
  constructor
  · intro v
    have hnot := disjoint_left.mp h v.2
    simpa [combined,hnot] using hh ⟨v.val,mem_union_right _ v.2⟩
  · intro v
    simpa [combined,v.2] using hh ⟨v.val,mem_union_left _ v.2⟩

theorem weight_pull (gs : Circuit V) (hp : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (E : Finset V) (e : ↥E → Bool) (ψ : State V) :
    (weight E e (applyGateList gs ψ) : ℂ) = innerState ψ (pull gs E e ψ) := by
  rw [weight_inner,applyGateList_adjoint _ hp]
  rfl

variable {L d K r : ℕ}

theorem proper (ks : List (Location L d)) (U : Location L d → Gate EdgeSpace) :
    ∀ g ∈ gates ks U, g.1 ≠ g.2.1 := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact (circuitEdges_proper (List.get_mem (circuitEdges L d) k)).1

theorem prune (P : Plan L d K r) (E : Finset (Site L))
    (U : Location L d → Gate EdgeSpace) {A : Finset (Site L)} (z : ↥A → Bool)
    (ha : A ⊆ P.allowed ∪ E) :
    weight A z (circuitState L d U) =
      weight A z (applyGateList (gates (relevant P E) U) (ketZero (Site L))) := by
  apply Complex.ofReal_injective
  change (weight A z (applyGateList (gates (locations L d) U) (ketZero (Site L))) : ℂ) = _
  rw [weight_pull _ (proper _ _),weight_pull _ (proper _ _),
    cancellation _ (increasing L d) U ha]
  rfl

def before (P : Plan L d K r) (E : Finset (Site L))
    (U : Location L d → Gate EdgeSpace) :=
  applyGateList (gates (preceding P E) U) (ketZero (Site L))

theorem terminal_inside (P : Plan L d K r) (U : Location L d → Gate EdgeSpace) :
    ∀ g ∈ gates (terminal P) U, g.1 ∈ P.region ∧ g.2.1 ∈ P.region := by
  intro g hg
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
  have hh := P.endpoints k (P.index_mem.mp (List.mem_filter.mp hk).1)
  exact ⟨(mem_filter.mp hh.1).1,(mem_filter.mp hh.2).1⟩

theorem terminal_outside (P : Plan L d K r) (U : Location L d → Gate EdgeSpace)
    {E : Finset (Site L)} (he : Disjoint E P.region) :
    ∀ g ∈ gates (terminal P) U, g.1 ∉ E ∧ g.2.1 ∉ E := by
  intro g hg
  have h := terminal_inside P U g hg
  exact ⟨disjoint_right.mp he h.1,disjoint_right.mp he h.2⟩

theorem exterior_trace (P : Plan L d K r) (U : Location L d → Gate EdgeSpace)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool) :
    weight E e (circuitState L d U) = weight E e (before P E U) ∧
    (weight E e (circuitState L d U) : ℂ) = (projector E e * density (before P E U)).trace := by
  have h : weight E e (circuitState L d U) = weight E e (before P E U) := by
    rw [prune P E U e (subset_union_right),reorder P he]
    unfold weight
    rw [← applyGateList_projectState_comm _ (terminal_outside P U he),
      applyGateList_normSq _ (proper _ _)]
    rfl
  exact ⟨h,by rw [h,weight_trace]⟩

theorem full_joint (P : Plan L d K r) (U : Location L d → Gate EdgeSpace)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool)
    {R : Finset (Site L)} (hr : R ⊆ P.allowed) (z : ↥R → Bool) :
    (joint E e R z (circuitState L d U) : ℂ) =
      innerState (projectState E e (before P E U))
        (pull (gates (terminal P) U) R z (projectState E e (before P E U))) := by
  have her := Disjoint.mono_right (hr.trans P.allowed_sub) he
  rw [joint_weight e z her,prune P E U _ (union_subset_union hr (Subset.refl E)),
    reorder P he,← joint_weight e z her,joint_pull _ (proper _ _) E e (terminal_outside P U he)]
  rfl

theorem completed_joint (P : Plan L d K r) (U : Location L d → Gate EdgeSpace)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool)
    {R : Finset (Site L)} (hr : R ⊆ P.allowed) (z : ↥R → Bool)
    (hp : 0 < weight E e (circuitState L d U)) :
    let ψ := before P E U
    let ρ := conditional P.region E e ψ
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (weight E e ψ : ℂ) • ρ = reducedOn P.region (projector E e * density ψ * projector E e) ∧
      ∃ A : Mat (Config ↥P.region),
        Represents P.region (pull (gates (terminal P) U) R z) A ∧
        (∀ W : Location L d → Gate EdgeSpace, (∀ k ∈ P.indices, ancestor P.allowed k → W k = U k) →
          Represents P.region (pull (gates P.indices W) R z) A) ∧
        (joint E e R z (circuitState L d U) : ℂ) =
          (weight E e (circuitState L d U) : ℂ) * (ρ * A).trace := by
  intro ψ ρ
  have hw := (exterior_trace P U he e).1
  have hp' : 0 < weight E e ψ := hw ▸ hp
  have hc := conditional_state P.region E e ψ hp'
  obtain ⟨A,hA⟩ := pull_matrix _ (terminal_inside P U) (hr.trans P.allowed_sub) z
  refine ⟨hc.1,hc.2,conditional_scale _ E e ψ hp',A,hA,?_,?_⟩
  · intro W hW
    rw [inserted P U W hr hW]
    exact hA
  rw [full_joint P U he e hr z,hw]
  exact conditional_trace P.region E e ψ hp' hA

end Cut

end
end Paper.ReviewSlide
