import Paper.CycleCircuitWalshCost
import Mathlib.MeasureTheory.Function.L2Space

/-!
# SM S3, the two product terms under one law

Cauchy–Schwarz applies on the joint space of gates and uniform spins.
The endpoint values may depend on all these same random coordinates.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole
open MeasureTheory Real FinalLayer
open Paper.CycleCircuit.WalshCost
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] {ν : Measure Ω}

theorem root_mem {p : Ω → ℝ} (hp : Integrable p ν) :
    MemLp (fun u => √|p u|) 2 ν := by
  have h := Real.continuous_sqrt.comp_aestronglyMeasurable hp.abs.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq h]
  simpa only [Function.comp_apply,Real.sq_sqrt (abs_nonneg _)] using hp.abs

theorem joint_cauchy {p q : Ω → ℝ} (hp : Integrable p ν) (hq : Integrable q ν) :
    Integrable (fun u => √|p u * q u|) ν ∧
    (∫ u, √|p u * q u| ∂ν) ≤ √((∫ u, |p u| ∂ν) * (∫ u, |q u| ∂ν)) := by
  have h₁ := root_mem hp
  have h₂ := root_mem hq
  have h₃ : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := fun u => √|p u|)
    (g := fun u => √|q u|) h₃
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using h₁) (by simpa using h₂)
  simp only [Real.rpow_two,Real.sq_sqrt (abs_nonneg _),← Real.sqrt_eq_rpow] at h
  have h₄ : 0 ≤ ∫ u, |p u| ∂ν := integral_nonneg fun _ => abs_nonneg _
  rw [Real.sqrt_mul h₄]
  simp_rw [abs_mul,Real.sqrt_mul (abs_nonneg _)]
  exact ⟨h₁.integrable_mul h₂,h⟩

variable [DecidableEq I] [Fintype I] [IsProbabilityMeasure ν]
  {m : Ω → Finset I → ℝ} {z : Ω → I → Bool}

theorem four_product (hf : FlipLaw ν (fun u => signed (m u) (z u)))
    (hz : ∀ i, Measurable (fun u => z u i)) {i j : I} (hij : i ≠ j)
    (g h : Finset I → ℝ) (a b c d : Bool) :
    Integrable (fun u => √|endpoint m z g i j a b u * endpoint m z h i j c d u|) ν ∧
    (∫ u, √|endpoint m z g i j a b u * endpoint m z h i j c d u| ∂ν) ≤
      4 * √(avgNorm ν (table m z g) * avgNorm ν (table m z h)) := by
  obtain ⟨hp,h₁⟩ := endpoint_bound hf hz g hij a b
  obtain ⟨hq,h₂⟩ := endpoint_bound hf hz h hij c d
  obtain ⟨h₃,h₄⟩ := joint_cauchy hp hq
  have hg : 0 ≤ avgNorm ν (table m z g) := integral_nonneg fun _ => abs_nonneg _
  refine ⟨h₃,h₄.trans ((Real.sqrt_le_sqrt (mul_le_mul h₁ h₂
    (integral_nonneg fun _ => abs_nonneg _) (by positivity))).trans_eq ?_)⟩
  rw [mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num)]

end
end Paper.ReviewWhole
