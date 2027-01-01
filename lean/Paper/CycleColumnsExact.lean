import Paper.TensorChainExactWork
import Paper.CycleColumnsStandard
import Paper.CyclePrecisionTV

/-!
# Exact arithmetic for a physical window query

The selected matching layers, rather than an assumed transfer matrix,
are the input to the complex contraction. Their time stamps are those
of the original schedule, including empty layers. The cost includes
constructing each matrix from its two adjacent column assignments.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.Sampler
open Paper.CycleCircuit Paper.TensorChain
open Paper.FinitePrecision (joint joint_split)
open Paper.ReadoutSeeds (Table select)
open Paper.OracleInput (cone)
open Paper.CyclePrecision (build build_accurate canonical_answers cone_matching cone_adj
  cone_inside cone_length)
open Paper.GatePrecision (encode)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}
variable (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ) (i : Site L)
  (x : Site L → Bool) (s : Bool)

def selectedLayers : List (Strip.Layer L) :=
  backwardCone (insert i (retainedWindow T w i)) (layers σ L d U)

private theorem select_entries (A : Finset (Site L)) (ls : List (Strip.Layer L)) (r : ℕ) :
    select A (ls.map (List.map (GatePrecision.entry r))) =
      (backwardConeAux A ls).map (List.map (GatePrecision.entry r)) := by
  induction ls generalizing A with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, select, backwardConeAux, ih, List.filter_map]
    rfl

theorem selected_entries (r : ℕ) :
    cone (build (fun k => encode r (U k))) (retainedWindow T w i) i =
      (selectedLayers U T w i).map (List.map (GatePrecision.entry r)) := by
  rw [build_entries, OracleInput.cone, ← List.map_reverse, select_entries, ← List.map_reverse]
  rfl

theorem selected_length : (selectedLayers U T w i).length = d := by
  have he := cone_length (build_accurate (canonical_answers U 0)) (retainedWindow T w i) i
  rw [selected_entries, List.length_map] at he
  exact he

def physical : Exact.Physical L d := fun t =>
  (selectedLayers U T w i).get (Fin.cast (selected_length U T w i).symm t)

theorem physical_layers : List.ofFn (physical U T w i) = selectedLayers U T w i := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, selected_length]
  · intro j hj hk
    simp [physical]

theorem physical_encoded (r : ℕ) :
    List.ofFn (Exact.encoded (physical U T w i) r) =
      cone (build (fun k => encode r (U k))) (retainedWindow T w i) i := by
  rw [selected_entries, ← physical_layers, List.map_ofFn]
  rfl

theorem physical_matching (t : Fin d) :
    TensorCost.Matching (Exact.layout (physical U T w i) t) := by
  apply (Exact.matching_iff _ 0 t).mp
  apply cone_matching (build_accurate (canonical_answers U 0)) (retainedWindow T w i) i
  rw [← physical_encoded]
  exact List.mem_ofFn.mpr ⟨t,rfl⟩

theorem physical_support (t : Fin d) (g : IntegerQuery.WordGate L)
    (hg : g ∈ Exact.layout (physical U T w i) t) :
    gridDist g.1 g.2.1 ≤ 1 ∧ inside w d i g.1.1 ∧ inside w d i g.2.1.1 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
  have ha := build_accurate (canonical_answers U 0)
  have he : GatePrecision.entry 0 k ∈
      (cone (build (fun j => encode 0 (U j))) (retainedWindow T w i) i).flatten := by
    rw [← physical_encoded]
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨t,rfl⟩, List.mem_map_of_mem hk⟩
  obtain ⟨h₁,h₂⟩ := cone_inside ha T w i _ he
  exact ⟨cone_adj ha _ _ (GatePrecision.entry 0 k) he, inside_of_ball h₁, inside_of_ball h₂⟩

/-- Exact joint event from one left-to-right sweep. -/
def exactEvent : ℂ × ℕ :=
  Exact.sweep (physical U T w i) (retainedWindow T w i) w i x s

theorem exactEvent_spec :
    (exactEvent U T w i x s).1 =
      (joint (born σ L d U) (retainedWindow T w i) i x s : ℂ) ∧
    (exactEvent U T w i x s).2 ≤ (L+2)*dim w d i ^ 5 := by
  have h := Exact.sweep_spec (physical U T w i) (retainedWindow T w i) w i x s
    (observed_inside T w d i) (physical_matching U T w i)
    (fun t g hg => (physical_support U T w i t g hg).1)
    (fun t g hg => (physical_support U T w i t g hg).2)
  rw [CyclePrecision.joint_on_backwardCone, applyLayers_flatten]
  rw [physical_layers] at h
  exact h

theorem joint_eq_projector (ψ : State (Site L)) (A : Finset (Site L)) :
    (joint (bornProb ψ) A i x s : ℂ) = innerState ψ (Strip.event A i x s ψ) := by
  unfold joint innerState
  rw [sum_filter, ← Equiv.sum_comp (configBoolEquiv (Site L)), Complex.ofReal_sum]
  apply sum_congr rfl
  intro y _
  simp only [Strip.event, Equiv.symm_apply_apply, bornProb]
  split
  · rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
  · simp

/-- The full complex projector identity, with zero imaginary part. -/
theorem exactEvent_projector :
    let ψ := state σ L d U
    (exactEvent U T w i x s).1 = innerState ψ (Strip.event (retainedWindow T w i) i x s ψ) :=
  (exactEvent_spec U T w i x s).1.trans (joint_eq_projector i x s _ _)

/-- The two calls share the same record. Two extra scalar operations cover
the sum and division, including the zero-mass fallback. -/
def exactTransition : ℝ × ℕ :=
  let a := exactEvent U T w i x false
  let b := exactEvent U T w i x true
  let q := a.1.re + b.1.re
  (if q = 0 then 1/2 else (if s then b.1.re else a.1.re) / q, a.2+b.2+2)

theorem exactTransition_cost :
    (exactTransition U T w i x s).2 ≤ 2*((L+2)*dim w d i ^ 5) + 2 := by
  rw [two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add
    (exactEvent_spec U T w i x false).2 (exactEvent_spec U T w i x true).2) _

theorem exactTransition_eq :
    (exactTransition U T w i x s).1 =
      condBitOn (born σ L d U) (retainedWindow T w i) i x s := by
  let p := born σ L d U
  let A := retainedWindow T w i
  have hs := joint_split p A i x
  simp only [exactTransition, fun t => (exactEvent_spec U T w i x t).1, Complex.ofReal_re]
  change (if joint p A i x false + joint p A i x true = 0 then 1/2
    else (if s then joint p A i x true else joint p A i x false) /
      (joint p A i x false + joint p A i x true)) = condBitOn p A i x s
  rw [hs, condBitOn, condFalseOn]
  by_cases hz : marginalOn p A x = 0
  · cases s <;> norm_num [hz, bit]
  · cases s
    · simp only [if_neg hz]
      rfl
    · simp only [if_neg hz]
      change joint p A i x true / marginalOn p A x =
        1 - joint p A i x false / marginalOn p A x
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, hs, div_self hz]

theorem exact_row_law (z : ↥T → Bool) :
    (∏ i ∈ T, (exactTransition U T w i (Sampler.pad T z) (Sampler.pad T z i)).1) =
      rowSampler (born σ L d U) T w z := by
  simp only [exactTransition_eq, rowSampler]

end
end Paper.CycleColumns
