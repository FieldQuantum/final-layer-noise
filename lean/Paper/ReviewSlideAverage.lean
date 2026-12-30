import Paper.ReviewSlideFresh
import Paper.ReviewSlideSlice

/-!
# First and second moments at a fixed exterior record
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


namespace Slice
variable {R Ω : Type} [Fintype R] [DecidableEq R]

def mean (A : Finset (Finset R)) (q : (R → Bool) → ℝ) :=
  ∫ r, |project A q r| ∂unifBool R

theorem mean_scale (A : Finset (Finset R)) (q : (R → Bool) → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    mean A (fun r => w * q r) = w * mean A q := by
  simp only [mean,project_scale,abs_mul,abs_of_nonneg hw,integral_const_mul]

theorem mean_square (A : Finset (Finset R)) (q : (R → Bool) → ℝ) :
    mean A q ^ 2 ≤ ∑ S ∈ A, walsh q S ^ 2 := by
  rw [← parseval]
  exact first_from_second Integrable.of_finite Integrable.of_finite

variable [TopologicalSpace Ω] {q : Ω → (R → Bool) → ℝ}

theorem continuous_walsh (h : ∀ r, Continuous (fun u => q u r)) (S : Finset R) :
    Continuous (fun u => walsh (q u) S) :=
  continuous_finset_sum _ fun r _ => (h r).mul continuous_const

theorem continuous_mean (A : Finset (Finset R)) (h : ∀ r, Continuous (fun u => q u r)) :
    Continuous (fun u => mean A (q u)) := by
  simp only [mean,integral_unifBool]
  refine continuous_const.mul (continuous_finset_sum _ fun r _ => Continuous.abs ?_)
  exact continuous_finset_sum _ fun S _ => (continuous_walsh h S).mul continuous_const

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

def moment (A : Finset (Finset R)) (p : Ω → (R → Bool) → ℝ) :=
  ∑ S ∈ A, ∫ u, walsh (p u) S ^ 2 ∂μ

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsProbabilityMeasure μ] in
theorem moment_scale (A : Finset (Finset R)) (p : Ω → (R → Bool) → ℝ) (w : ℝ) :
    moment μ A (fun u r => w * p u r) = w ^ 2 * moment μ A p := by
  simp only [moment,walsh,mul_assoc,←mul_sum,mul_pow,integral_const_mul]

theorem mean_sqrt (A : Finset (Finset R)) (h : ∀ r, Continuous (fun u => q u r)) :
    (∫ u, mean A (q u) ∂μ) ≤ Real.sqrt (moment μ A q) := by
  have hn (u : Ω) : 0 ≤ mean A (q u) := integral_nonneg fun _ => abs_nonneg _
  have hi : Integrable (fun u => mean A (q u)) μ :=
    (continuous_mean A h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun u => mean A (q u) ^ 2) μ :=
    ((continuous_mean A h).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs (S : Finset R) : Integrable (fun u => walsh (q u) S ^ 2) μ :=
    ((continuous_walsh h S).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl := first_from_second hi hj
  simp_rw [abs_of_nonneg (hn _)] at hl
  apply Real.le_sqrt_of_sq_le
  unfold moment
  rw [←integral_finset_sum A (fun S _ => hs S)]
  exact hl.trans (integral_mono hj (integrable_finset_sum _ (fun S _ => hs S))
    (fun u => mean_square A (q u)))

end Slice

end
end Paper.ReviewSlide
