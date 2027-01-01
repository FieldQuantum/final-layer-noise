import Paper.ReviewMaskavgRotations
import Paper.CycleCircuitSingle
import Paper.CycleCircuitHaar

/-!
# S4. Rotation insertion under every cyclic order

A measurable determinant correction at each last gate gives an SU(4)
left action for arbitrary integrable tests, while preserving the
measurement probabilities of the circuit with output rotations.
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SpecialUnitary Paper.HaarMeasure
open Paper.DepthGeometry (Cyclic)
open Paper.SingleSiteConcrete (blockSingles)
noncomputable section

variable {σ : ℕ → Fin 4} {L d m : ℕ}
variable (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
variable (W : Finset (Site L)) (enum : Fin m ≃ ↥W)

def cycleFactors (x : Cube m (Gate Qubit)) (i : Index σ L d) : SU4 :=
  normalizeGate (absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
    (blockSingles W enum x) i)

theorem cycleFactors_measurable : Measurable (cycleFactors hσ hL hd W enum) := by
  have hm := ((CycleCircuit.continuous_absorbFactor _ (edges_touching_nonempty hσ hL hd)).comp
    (CycleCircuit.continuous_blockSingles W enum)).measurable
  exact measurable_pi_lambda _ fun i => normalize_measurable.comp
    ((measurable_pi_apply i).comp hm)

theorem cycle_action (x : Cube m (Gate Qubit)) (U : Index σ L d → SU4) :
    born σ L d (embed (leftAction (cycleFactors hσ hL hd W enum) x U)) =
      bornProb (applyAllSingles (blockSingles W enum x) (state σ L d (embed U))) := by
  rw [state_absorb_singles hσ hL hd]
  apply CycleCircuit.born_eq
  intro i
  let A := absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
    (blockSingles W enum x) i
  refine ⟨detCorrection A,correction_unit A,?_⟩
  change (detCorrection A • A.val) * (U i).val.val =
    detCorrection A • (A.val * (U i).val.val)
  rw [smul_mul_assoc]

theorem cycle_average {f : (Index σ L d → SU4) → ℝ}
    (hf : Integrable f (productHaar _)) :
    let R := leftAction (cycleFactors hσ hL hd W enum)
    let ν := productHaar (Index σ L d)
    let μ := axes haarU2 m
    MeasurePreserving (fun p => R p.2 p.1) (ν.prod μ) ν ∧
    Integrable (fun p => f (R p.2 p.1)) (ν.prod μ) ∧
    (∫ u, f u ∂ν) = ∫ x, ∫ u, f (R x u) ∂ν ∂μ ∧
    (∫ x, ∫ u, f (R x u) ∂ν ∂μ) = ∫ u, ∫ x, f (R x u) ∂μ ∂ν := by
  intro R ν μ
  have hcoe : Measurable (fun U : SU4 => U.val) := measurable_subtype_coe
  letI : MeasurableMul₂ SU4 :=
    ⟨((hcoe.comp measurable_fst).mul (hcoe.comp measurable_snd)).subtype_mk
      (p := fun U => U ∈ special) (h := fun p => special.mul_mem p.1.property p.2.property)⟩
  have hm := product_left_meas (cycleFactors_measurable hσ hL hd W enum)
  have hr := product_left haarSU4 (cycleFactors hσ hL hd W enum)
  have hp := random_preserving (μ := μ) hm hr
  exact ⟨hp,(hp.integrable_comp hf.aestronglyMeasurable).mpr hf,random_mean hm hr hf⟩

end
end Paper.ReviewMaskavg
