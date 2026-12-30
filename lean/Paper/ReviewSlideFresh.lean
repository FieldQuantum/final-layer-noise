import Paper.ReviewSlideJoint

/-!
# Independent gate insertion by a deterministic permutation of two Haar tables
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
variable {L d K r : ℕ}

abbrev Two (L d : ℕ) := Location L d ⊕ Location L d
abbrev Draw (L d : ℕ) := Two L d → Gate EdgeSpace
abbrev Table (L d : ℕ) := Location L d → Gate EdgeSpace

def original (t : Draw L d) : Table L d := t ∘ Sum.inl

def external (P : Plan L d K r) (t : Draw L d) (k : Location L d) :=
  if live P k then t (Sum.inr k) else t (Sum.inl k)

def completed (P : Plan L d K r) (t : Draw L d) (k : Location L d) :=
  if live P k then t (Sum.inl k) else t (Sum.inr k)

def exchange (P : Plan L d K r) : Two L d → Two L d
  | .inl k => if live P k then .inr k else .inl k
  | .inr k => if live P k then .inl k else .inr k

theorem involutive (P : Plan L d K r) : Function.Involutive (exchange P) := by
  rintro (k|k) <;> by_cases h : live P k <;> simp [exchange,h]

theorem independent (P : Plan L d K r) :
    MeasurePreserving (fun t : Draw L d => (external P t,completed P t))
      (circuitHaar (Two L d)) ((circuitHaar (Location L d)).prod (circuitHaar (Location L d))) := by
  let e : Equiv.Perm (Two L d) := ⟨exchange P,exchange P,involutive P,involutive P⟩
  have h := (measurePreserving_circuitHaar_sum (α := Location L d) (β := Location L d)).comp
    (measurePreserving_circuitHaar_equiv e)
  have he : (fun t : Draw L d => (external P t,completed P t)) =
      (fun U : Draw L d => (U ∘ Sum.inl, U ∘ Sum.inr)) ∘
      (fun t : Draw L d => fun x => t (e.symm x)) := by
    funext t
    apply Prod.ext <;> funext k <;> by_cases hk : live P k <;>
      simp [external,completed,e,exchange,hk]
  rw [he]
  exact h

theorem original_draws (L d : ℕ) :
    MeasurePreserving (fun t : Draw L d => (original t,t ∘ Sum.inr))
      (circuitHaar (Two L d)) ((circuitHaar (Location L d)).prod (circuitHaar (Location L d))) :=
  measurePreserving_circuitHaar_sum

theorem external_equal (P : Plan L d K r) (E : Finset (Site L)) (t : Draw L d) :
    before P E (external P t) = before P E (original t) := by
  unfold before
  have he : gates (preceding P E) (external P t) = gates (preceding P E) (original t) := by
    refine List.map_congr_left fun k hk => ?_
    have hn : ¬ live P k := by simpa using (List.mem_filter.mp hk).2
    simp [external,original,hn]
  rw [he]

theorem completed_equal (P : Plan L d K r) (t : Draw L d)
    {R : Finset (Site L)} (hr : R ⊆ P.allowed) (z : ↥R → Bool) :
    pull (gates P.indices (completed P t)) R z =
      pull (gates (terminal P) (original t)) R z := by
  refine inserted P _ _ hr ?_ z
  intro k hk ha
  have h : live P k := ⟨P.index_mem.mp hk,ha⟩
  simp [completed,original,h]

theorem replacement (P : Plan L d K r) (t : Draw L d)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool)
    {R : Finset (Site L)} (hr : R ⊆ P.allowed) (z : ↥R → Bool) :
    joint E e R z (circuitState L d (original t)) =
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

theorem record (P : Plan L d K r) (t : Draw L d)
    {E : Finset (Site L)} (he : Disjoint E P.region) (e : ↥E → Bool) :
    weight E e (circuitState L d (original t)) = weight E e (before P E (external P t)) := by
  rw [external_equal]
  exact (exterior_trace P _ he e).1

end Cut

end
end Paper.ReviewSlide
