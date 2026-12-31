import Paper.CyclePrecisionMean
import Paper.ReviewMaskavgIteration

/-!
# Error budget of the row sampler under certain erasure

The exact retained string is empty. The only term left in the uniform
majorant is the finite-precision budget for the random words.
-/
set_option autoImplicit false
namespace Paper.NewBounds
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.OracleInput Paper.CyclePrecision
open Paper.SpecialUnitary (productHaar)
noncomputable section

theorem retained_one (σ : ℕ → Fin 4) (L d w : ℕ) (U : Gates σ L d) :
    retainedTV σ L d w 1 U = 0 := by
  have he : marginalDist (born σ L d U) ∅ = rowSampler (born σ L d U) ∅ w := by
    funext y
    have ha : univ.filter (agreeOn ∅ (pad (∅ : Finset (Site L)) y)) = univ := by
      ext x
      simp [agreeOn]
    simp [marginalDist, marginalOn, ha, born_sum, rowSampler]
  simp only [retainedTV, ReviewMaskavg.certain_loss, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true]
  rw [Finset.sdiff_self, he]
  simp [tv]

theorem majorant_one (σ : ℕ → Fin 4) (L d K M : ℕ) (hM : 2 ≤ M) :
    Integrable (majorant σ L d K M 1) (productHaar (Index σ L d)) ∧
      (∫ X, majorant σ L d K M 1 X ∂productHaar (Index σ L d)) ≤ 1/2 := by
  have hc : majorant σ L d K M 1 =
      fun _ => ↑(L*L) * (3 / (2:ℝ)^bits (L*L) M) := by
    funext X
    simp only [majorant, retained_one, zero_add]
  rw [hc]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const]
  simp [-Nat.cast_mul]
  have h := coin_budget (L*L) (by norm_num : (0:ℝ) < 1/2)
    (M := M) (by linarith [show (2:ℝ) ≤ M by exact_mod_cast hM])
  have hl : ↑(L*L) * (3 / (2:ℝ)^bits (L*L) M) ≤ (1:ℝ)/2/2 :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)) h
  linarith only [hl]

end
end Paper.NewBounds
