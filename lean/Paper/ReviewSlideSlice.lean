import Paper.ReviewSlideSelectors

/-!
# Empty-cell summation, Born weights and Parseval at a fixed exterior record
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
variable {R T E : Type} [Fintype R] [Fintype T] [Fintype E]
  [DecidableEq R] [DecidableEq T] [DecidableEq E]

def project (A : Finset (Finset R)) (q : (R → Bool) → ℝ) (x : R → Bool) :=
  ∑ S ∈ A, signedWalsh q x S

theorem project_scale (A : Finset (Finset R)) (q : (R → Bool) → ℝ) (c : ℝ) (x : R → Bool) :
    project A (fun r => c*q r) x = c*project A q x := by
  simp only [project,signedWalsh,walsh,mul_assoc,←mul_sum]

theorem parseval (A : Finset (Finset R)) (q : (R → Bool) → ℝ) :
    (∫ x, project A q x ^ 2 ∂unifBool R) = ∑ S ∈ A, walsh q S ^ 2 := by
  simp only [project,sq,sum_mul_sum,signedWalsh]
  rw [integral_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ => Integrable.of_finite]
  refine sum_congr rfl fun S hS => ?_
  rw [integral_finset_sum _ fun _ _ => Integrable.of_finite]
  simp_rw [mul_mul_mul_comm (walsh q S) (character _ S) (walsh q _),integral_const_mul,
    Selectors.ortho]
  simp [mul_ite,hS]

variable (p : (R → Bool) → (T → Bool) → (E → Bool) → ℝ)

def joint (e : E → Bool) (r : R → Bool) := ∑ t, p r t e

def weight (e : E → Bool) := ∑ r, joint p e r

def law (e : E → Bool) (r : R → Bool) := joint p e r / weight p e

variable (hp : ∀ r t e, 0 ≤ p r t e)

include hp in
omit [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E] in
theorem nonneg (e : E → Bool) (r : R → Bool) : 0 ≤ joint p e r :=
  sum_nonneg fun _ _ => hp _ _ _

include hp in
omit [Fintype E] [DecidableEq E] in
theorem weight_nonneg (e : E → Bool) : 0 ≤ weight p e :=
  sum_nonneg fun r _ => nonneg p hp e r

include hp in
omit [Fintype E] [DecidableEq E] in
theorem zero (e : E → Bool) (he : weight p e = 0) (r : R → Bool) : joint p e r = 0 :=
  le_antisymm ((single_le_sum (f := joint p e) (fun y _ => nonneg p hp e y)
    (mem_univ r)).trans_eq he) (nonneg p hp e r)

include hp in
omit [Fintype E] [DecidableEq E] in
theorem slice (e : E → Bool) (r : R → Bool) :
    joint p e r = weight p e * law p e r := by
  by_cases he : weight p e = 0
  · rw [zero p hp e he,he,zero_mul]
  exact (mul_div_cancel₀ _ he).symm

omit [Fintype E] [DecidableEq E] in
theorem law_sum (e : E → Bool) (he : 0 < weight p e) :
    ∑ r, law p e r = 1 := by
  unfold law
  rw [←sum_div]
  exact div_self he.ne'

include hp in
omit [DecidableEq E] in
theorem empty_average (e : E → Bool) (r : R → Bool) :
    (∫ t, (2:ℝ)^(Fintype.card E + Fintype.card R + Fintype.card T) * p r t e ∂unifBool T)
      = (2:ℝ)^Fintype.card E * weight p e * ((2:ℝ)^Fintype.card R * law p e r) := by
  rw [integral_unifBool,←mul_sum,pow_add,pow_add]
  change _ * (_ * joint p e r) = _
  rw [slice p hp e r]
  field_simp
  ring

include hp in
theorem born_weights (A : Finset (Finset R)) :
    (∫ e, (∫ r, |project A (fun y => (2:ℝ)^Fintype.card E * joint p e y) r| ∂unifBool R)
      ∂unifBool E) =
    ∑ e, weight p e * ∫ r, |project A (law p e) r| ∂unifBool R := by
  have ht (e) : (fun y => (2:ℝ)^Fintype.card E * joint p e y) =
      (fun y => ((2:ℝ)^Fintype.card E * weight p e) * law p e y) := by
    funext y
    rw [slice p hp e y,mul_assoc]
  have hu (e) : 0 ≤ (2:ℝ)^Fintype.card E * weight p e :=
    mul_nonneg (by positivity) (weight_nonneg p hp e)
  rw [integral_unifBool,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [ht]
  simp_rw [project_scale,abs_mul ((2:ℝ)^Fintype.card E * weight p e),abs_of_nonneg (hu e)]
  rw [integral_const_mul]
  field_simp
  ring

end Slice

end
end Paper.ReviewSlide
