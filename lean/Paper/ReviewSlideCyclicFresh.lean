import Paper.ReviewSlideCyclicJoint

/-!
# Product Haar sampling after completion of any terminal cut
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

namespace Projector
open Paper.ReviewSlide.Cut (Circuit pull pull_cons outside_pull weight weight_pull joint joint_weight joint_pull
  conditional conditional_state conditional_scale conditional_trace projector pull_matrix Represents weight_trace)

abbrev Two (σ : ℕ → Fin 4) (L d : ℕ) := Index σ L d ⊕ Index σ L d
abbrev Draw (σ : ℕ → Fin 4) (L d : ℕ) := Two σ L d → Gate EdgeSpace
abbrev Table (σ : ℕ → Fin 4) (L d : ℕ) := Index σ L d → Gate EdgeSpace

def original (t : Draw σ L d) : Table σ L d := t ∘ Sum.inl

def external (P : ShellCut.Cut σ L d) (t : Draw σ L d) (k : Index σ L d) :=
  if live P k then t (Sum.inr k) else t (Sum.inl k)

def completed (P : ShellCut.Cut σ L d) (t : Draw σ L d) (k : Index σ L d) :=
  if live P k then t (Sum.inl k) else t (Sum.inr k)

def exchange (P : ShellCut.Cut σ L d) : Two σ L d → Two σ L d
  | .inl k => if live P k then .inr k else .inl k
  | .inr k => if live P k then .inl k else .inr k

theorem involutive (P : ShellCut.Cut σ L d) : Function.Involutive (exchange P) := by
  rintro (k|k) <;> by_cases h : live P k <;> simp [exchange,h]

theorem independent (P : ShellCut.Cut σ L d) :
    MeasurePreserving (fun t : Draw σ L d => (external P t,completed P t))
      (circuitHaar (Two σ L d)) ((circuitHaar (Index σ L d)).prod (circuitHaar (Index σ L d))) := by
  let e : Equiv.Perm (Two σ L d) := ⟨exchange P,exchange P,involutive P,involutive P⟩
  have h := (measurePreserving_circuitHaar_sum (α := Index σ L d) (β := Index σ L d)).comp
    (measurePreserving_circuitHaar_equiv e)
  have he : (fun t : Draw σ L d => (external P t,completed P t)) =
      (fun U : Draw σ L d => (U ∘ Sum.inl, U ∘ Sum.inr)) ∘
      (fun t : Draw σ L d => fun x => t (e.symm x)) := by
    funext t
    apply Prod.ext <;> funext k <;> by_cases hk : live P k <;>
      simp [external,completed,e,exchange,hk]
  rw [he]
  exact h

theorem original_draws (σ : ℕ → Fin 4) (L d : ℕ) :
    MeasurePreserving (fun t : Draw σ L d => (original t,t ∘ Sum.inr))
      (circuitHaar (Two σ L d)) ((circuitHaar (Index σ L d)).prod (circuitHaar (Index σ L d))) :=
  measurePreserving_circuitHaar_sum

theorem external_equal (P : ShellCut.Cut σ L d) (E : Finset (Site L)) (t : Draw σ L d) :
    before P E (external P t) = before P E (original t) := by
  unfold before
  have he : gates (preceding P E) (external P t) = gates (preceding P E) (original t) := by
    refine List.map_congr_left fun k hk => ?_
    have hn : ¬ live P k := by simpa using (List.mem_filter.mp hk).2
    simp [external,original,hn]
  rw [he]

theorem completed_equal (P : ShellCut.Cut σ L d) (t : Draw σ L d)
    {R : Finset (Site L)} (hr : R ⊆ P.allowed) (z : ↥R → Bool) :
    pull (gates P.indices (completed P t)) R z =
      pull (gates (terminal P) (original t)) R z := by
  refine inserted P _ _ hr ?_ z
  intro k hk ha
  have h : live P k := ⟨P.index_mem.mp hk,ha⟩
  simp [completed,original,h]

theorem replacement (P : ShellCut.Cut σ L d) (t : Draw σ L d)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool)
    {R : Finset (Site L)} (hr : R ⊆ P.allowed) (z : ↥R → Bool) :
    joint E e R z (state σ L d (original t)) =
      joint E e R z (applyGateList (gates P.indices (completed P t))
        (before P E (external P t))) := by
  have hg : ∀ g ∈ gates P.indices (completed P t), g.1 ∉ E ∧ g.2.1 ∉ E := by
    intro g h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hh := P.endpoints k (P.index_mem.mp hk)
    exact ⟨disjoint_right.mp he (mem_filter.mp hh.1).1,
      disjoint_right.mp he (mem_filter.mp hh.2).1⟩
  apply Complex.ofReal_injective
  rw [full_joint P _ he e hr z,joint_pull _ (proper _ _) E e hg,completed_equal P t hr z,
    external_equal]

theorem record (P : ShellCut.Cut σ L d) (t : Draw σ L d)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool) :
    weight E e (state σ L d (original t)) = weight E e (before P E (external P t)) := by
  rw [external_equal]
  exact (exterior_trace P _ he e).1


end Projector

end
end Paper.ReviewSlideCyclic
