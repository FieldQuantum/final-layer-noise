import Paper.CycleCircuitHaar
import Paper.ShellCutCircuit
import Mathlib.Probability.Independence.Basic

/-!
# Gate coordinates and their joint laws

Each coordinate of the gate list corresponds to one pair of a layer and
a physical bond. This gives independent Haar variables at different
occurrences of the same bond, as well as at different bonds in one layer.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory ProbabilityTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary Paper.DepthGeometry
open Paper.ShellCut (timedEdges timedEdges_nodup timedEdges_get_eq timedEdges_length layerOf)
noncomputable section

section Product
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem eval_law (i : ι) :
    (Measure.pi (fun _ : ι => μ)).map (fun U => U i) = μ := by
  classical
  ext s hs
  have he : (fun U : ι → Ω => U i) ⁻¹' s =
      Set.univ.pi (fun j : ι => if j = i then s else Set.univ) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simpa using h
      · simp [hj]
    · intro h; simpa using h i
  rw [Measure.map_apply (measurable_pi_apply i) hs, he, Measure.pi_pi, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem eval_independent (ι : Type) [Fintype ι] :
    iIndepFun (fun i : ι => fun U : ι → Ω => U i) (Measure.pi (fun _ : ι => μ)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  simp_rw [eval_law μ]
  exact Measure.map_id

end Product

variable {σ : ℕ → Fin 4} {L d : ℕ}

theorem gates_independent (σ : ℕ → Fin 4) (L d : ℕ) :
    iIndepFun (fun i : Index σ L d => fun U : Gates σ L d => U i)
      (circuitHaar (Index σ L d)) := eval_independent haarU4 _

theorem gates_law (i : Index σ L d) :
    (circuitHaar (Index σ L d)).map (fun U => U i) = haarU4 := eval_law haarU4 i

theorem special_independent (σ : ℕ → Fin 4) (L d : ℕ) :
    iIndepFun (fun i : Index σ L d => fun S : Index σ L d → SU4 => S i)
      (productHaar (Index σ L d)) := eval_independent haarSU4 _

theorem special_law (i : Index σ L d) :
    (productHaar (Index σ L d)).map (fun S => S i) = haarSU4 := eval_law haarSU4 i

/-- The physical gate is specified by time and bond. -/
abbrev Timed (σ : ℕ → Fin 4) (L d : ℕ) :=
  {a : ℕ × Site L × Site L // a.1 < d ∧ a.2 ∈ matchingEdges L (σ a.1)}

def timed (k : Index σ L d) : Timed σ L d :=
  ⟨(layerOf σ L d k, (edges σ L d).get k), ShellCut.layerOf_spec σ L d k⟩

theorem timed_bijective (σ : ℕ → Fin 4) (L d : ℕ) : Function.Bijective (timed (σ := σ)
    (L := L) (d := d)) := by
  constructor
  · intro i j h
    have he : (layerOf σ L d i, (edges σ L d).get i) =
        (layerOf σ L d j, (edges σ L d).get j) := congrArg Subtype.val h
    rw [← timedEdges_get_eq, ← timedEdges_get_eq] at he
    have hi := List.nodup_iff_injective_get.mp (timedEdges_nodup σ L d) he
    exact Fin.ext (by simpa using congrArg Fin.val hi)
  · rintro ⟨⟨t,e⟩, ht, he⟩
    have hm : (t,e) ∈ timedEdges σ L d := by
      exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    let k : Index σ L d := ⟨i.val, by rw [← timedEdges_length]; exact i.isLt⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact (timedEdges_get_eq σ L d k).symm.trans hi

def timedEquiv (σ : ℕ → Fin 4) (L d : ℕ) : Index σ L d ≃ Timed σ L d :=
  Equiv.ofBijective timed (timed_bijective σ L d)

theorem special_timed (σ : ℕ → Fin 4) (L d : ℕ) :
    iIndepFun (fun a : Timed σ L d => fun S : Index σ L d → SU4 =>
      S ((timedEquiv σ L d).symm a)) (productHaar (Index σ L d)) :=
  (special_independent σ L d).precomp (timedEquiv σ L d).symm.injective

theorem special_pair (a b : Timed σ L d) (h : a ≠ b) :
    (productHaar (Index σ L d)).map
      (fun S => (S ((timedEquiv σ L d).symm a), S ((timedEquiv σ L d).symm b))) =
      haarSU4.prod haarSU4 := by
  have hp := (special_timed σ L d).indepFun h
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable).mp hp
  simpa only [special_law] using he

/-- The same edge, one complete period later, receives an independent gate. -/
theorem special_repeated_bond (hσ : Cyclic σ) {t : ℕ} (ht : t+4 < d)
    {e : Site L × Site L} (he : e ∈ matchingEdges L (σ t)) :
    let a : Timed σ L d := ⟨(t,e), by dsimp; omega, he⟩
    let b : Timed σ L d := ⟨(t+4,e), ht, by dsimp; rw [period_four hσ]; exact he⟩
    (productHaar (Index σ L d)).map
      (fun S => (S ((timedEquiv σ L d).symm a), S ((timedEquiv σ L d).symm b))) =
      haarSU4.prod haarSU4 := by
  intro a b
  apply special_pair
  intro h
  have heq : t = t+4 := congrArg (fun i => i.val.1) h
  omega

end
end Paper.CycleCircuit
