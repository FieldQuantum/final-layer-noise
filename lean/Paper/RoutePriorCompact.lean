import Paper.ReviewMaskavgRecords
import Paper.ReviewMaskavgCycle
import Paper.CycleCircuitPrior

/-!
# S4. From the compact gap to the physical gate average

Use the common gap on normalized affine functions for each exterior
record. The response contains the mass of the record. Sum at fixed gates
and integrate over the special-unitary ensemble only after this step.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SphereAxis Paper.HaarMeasure Paper.SpecialUnitary
open Paper.ReviewMaskavg (Frame cycleFactors cycle_average records single full)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {M m L d : ℕ} {σ : ℕ → Fin 4} {r η : ℝ}

/-- Uniform comparison of the three functionals on actual measurement
axes for every admissible block size. -/
def CompactRate (M : ℕ) (r η : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ M → ∀ g : Frame k → ℝ, AffineAxes concreteAxisLaw g →
    single concreteAxisLaw g ≤ (1-η)*normMean haarU2 g + η/r*full haarU2 g

/-- Apply the same compact gap to all exterior records at fixed gates.
All three expressions retain the same factor of two to the block size. -/
theorem compact_records {Z : Type} [Fintype Z] (hu : CompactRate M r η)
    (hm : 0 < m) (hmM : m ≤ M)
    (g : Z → Frame m → ℝ) (hg : ∀ z, AffineAxes concreteAxisLaw (g z)) :
    let T := fun x z s => g z (orient concreteAxisLaw s x)
    let μ := axes haarU2 m
    (∑ i, ∫ x, ∑ z, eraseOne (T x z) i ∂μ)/(m:ℝ) ≤
      (1-η)*(∫ x, ∑ z, tableNorm (T x z) ∂μ) + η/r*(∫ x, ∑ z, eraseAll (T x z) ∂μ) := by
  dsimp only
  obtain ⟨hn,ho,ha⟩ := records hg
  rw [hn,ho,ha,mul_left_comm (1-η),mul_left_comm (η/r),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => hu m hm hmM _ (hg z)

variable (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
variable (V : Finset (Site L)) (enum : Fin m ≃ ↥V)

/-- Insert independent direction choices, then interchange the two
averages. This applies to each statistic of the already marginalized
table, with the same product of Haar measures. -/
theorem inserted_mean {f : (Index σ L d → SU4) → ℝ}
    (hf : Integrable f (productHaar (Index σ L d))) :
    let R := leftAction (cycleFactors hσ hL hd V enum)
    let ν := productHaar (Index σ L d)
    Integrable (rotated haarU2 R f) ν ∧
      (∫ U, rotated haarU2 R f U ∂ν) = ∫ U, f U ∂ν := by
  obtain ⟨_,hi,h₁,h₂⟩ := cycle_average hσ hL hd V enum hf
  exact ⟨hi.integral_prod_left,(h₁.trans h₂).symm⟩

/-- Average the fixed-gate estimate and remove the inserted rotations.
There is no exchange of a norm with an expectation. -/
theorem compact_deletion {Z : Type} [Fintype Z] (hu : CompactRate M r η)
    (hm : 0 < m) (hmM : m ≤ M)
    (T : (Index σ L d → SU4) → Z → Bits m → ℝ)
    (hrot : ∀ U, ∃ g : Z → Frame m → ℝ, (∀ z, AffineAxes concreteAxisLaw (g z)) ∧
      ∀ x z, T (leftAction (cycleFactors hσ hL hd V enum) x U) z =
        fun s => g z (orient concreteAxisLaw s x)) :
    let ν := productHaar (Index σ L d)
    Integrable (fun U => ∑ z, tableNorm (T U z)) ν →
    (∀ i, Integrable (fun U => ∑ z, eraseOne (T U z) i) ν) →
    Integrable (fun U => ∑ z, eraseAll (T U z)) ν →
    (∑ i, ∫ U, ∑ z, eraseOne (T U z) i ∂ν)/(m:ℝ) ≤
      (1-η)*(∫ U, ∑ z, tableNorm (T U z) ∂ν) + η/r*(∫ U, ∑ z, eraseAll (T U z) ∂ν) := by
  intro ν hn ho ha
  have hn' := inserted_mean hσ hL hd V enum hn
  have ho' := fun i => inserted_mean hσ hL hd V enum (ho i)
  have ha' := inserted_mean hσ hL hd V enum ha
  unfold ν at *
  simp_rw [← hn'.2,← ha'.2,fun i => (ho' i).2.symm]
  refine mean_comparison (fun i => (ho' i).1) hn'.1 ha'.1 ?_
  intro U
  obtain ⟨g,hg,hT⟩ := hrot U
  simp only [rotated,hT]
  exact compact_records hu hm hmM g hg

end
end Paper.RoutePrior
