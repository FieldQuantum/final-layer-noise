import Paper.ArxivFigure
import Paper.Seeded.ChannelsConcrete
import Paper.Seeded.SpecialHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Agreement of the two Figure 1a circuit models

The integer column sampler in commit ee08158 numbers V1 before V0.
The arbitrary-cycle library uses the opposite numbering and applies a
permutation in `ArxivFigure.order`. The list comparison preserves the
order and multiplicity of gate occurrences, including incomplete cycles.
The theorems compare physical inputs and targets. The samplers themselves
retain their own precision conventions, random tapes and depth hypotheses.
-/
set_option autoImplicit false
namespace Paper.SeededBridge
open FinalLayer MeasureTheory
open Paper.Circuit Paper.CycleCircuit
noncomputable section

theorem matching_eq (L : ℕ) (r : Fin 4) :
    Seeded.Circuit.matchingEdges L r = ArxivFigure.matching L r := by
  fin_cases r <;> rfl

theorem edges_eq (L d : ℕ) :
    Seeded.Circuit.circuitEdges L d = edges ArxivFigure.order L d := by
  rw [ArxivFigure.figure_edges]
  simp only [Seeded.Circuit.circuitEdges, matching_eq, standard]

/-- The same matrix at each position in the ordered list. -/
def reindex {L d : ℕ} (U : Gates ArxivFigure.order L d) :
    Fin (Seeded.Circuit.circuitEdges L d).length → Gate EdgeSpace :=
  fun i => U (Fin.cast (congrArg List.length (edges_eq L d)) i)

private theorem state_on_list {L : ℕ} {s t : List (Site L × Site L)}
    (h : s = t) (U : Fin t.length → Gate EdgeSpace) :
    Seeded.Circuit.applyGateList
        (Seeded.Circuit.zipGates s (fun i => U (Fin.cast (congrArg List.length h) i)))
        (Seeded.Circuit.ketZero (Site L)) =
      applyGateList (zipGates t U) (ketZero (Site L)) := by
  subst s
  rfl

theorem state_eq {L d : ℕ} (U : Gates ArxivFigure.order L d) :
    Seeded.Circuit.circuitState L d (reindex U) = state ArxivFigure.order L d U :=
  state_on_list (edges_eq L d) U

theorem born_eq {L d : ℕ} (U : Gates ArxivFigure.order L d) :
    Seeded.Circuit.circuitBorn L d (reindex U) = born ArxivFigure.order L d U := by
  rw [Seeded.Circuit.circuitBorn, state_eq]
  rfl

theorem readout_eq {L d : ℕ} (U : Gates ArxivFigure.order L d)
    {γ : ℝ} (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    Seeded.ChannelsConcrete.noisyBorn
        (Seeded.ChannelsConcrete.depolarizingChannel γ h₀ h₁)
        (Seeded.Circuit.circuitState L d (reindex U)) =
      ChannelsConcrete.noisyBorn (ChannelsConcrete.depolarizingChannel γ h₀ h₁)
        (state ArxivFigure.order L d U) := by
  rw [state_eq]
  rfl

/-- The phase projection and the direct construction give the same
normalized Haar law on the determinant-one subgroup. -/
theorem haar_eq : Seeded.SpecialHaar.gateSU = SpecialUnitary.haarSU4 := by
  let μ : Measure SpecialUnitary.SU4 := Seeded.SpecialHaar.gateSU
  letI : IsProbabilityMeasure μ := Seeded.SpecialHaar.gateSU_haar.2
  letI : μ.IsHaarMeasure := Seeded.SpecialHaar.gateSU_haar.1
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ SpecialUnitary.haarSU4

theorem ensemble_eq (ι : Type) [Fintype ι] :
    MeasurePreserving SpecialUnitary.embed (SpecialUnitary.productHaar ι)
      (Seeded.SpecialHaar.circuitSU ι) := by
  unfold SpecialUnitary.productHaar Seeded.SpecialHaar.circuitSU
  rw [haar_eq]
  exact measurePreserving_pi (fun _ : ι => SpecialUnitary.haarSU4)
    (fun _ => SpecialUnitary.haarSU4.map Subtype.val)
    (fun _ => ⟨measurable_subtype_coe, rfl⟩)

/-- Reindex the very same independent gates used by the all-cycle library.
This compares the measures on the two actual gate-list index types. -/
theorem inputs_eq (L d : ℕ) :
    MeasurePreserving (fun S => reindex (L := L) (d := d) (SpecialUnitary.embed S))
      (SpecialUnitary.productHaar (Index ArxivFigure.order L d))
      (Seeded.SpecialHaar.circuitSU (Fin (Seeded.Circuit.circuitEdges L d).length)) := by
  have transfer (m n : ℕ) (h : m = n) :
      MeasurePreserving (fun (S : Fin n → SpecialUnitary.SU4) (i : Fin m) =>
          SpecialUnitary.embed S (Fin.cast h i))
        (SpecialUnitary.productHaar (Fin n)) (Seeded.SpecialHaar.circuitSU (Fin m)) := by
    subst n
    exact ensemble_eq (Fin m)
  exact transfer _ _ (congrArg List.length (edges_eq L d))

end
end Paper.SeededBridge
