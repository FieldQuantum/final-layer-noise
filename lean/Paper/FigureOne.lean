import Paper.ReviewIterateFigures
import Paper.BasisTraceDepolarizing
import Paper.Sampler

/-!
# The concrete illustrations of Figure 1

Rows and columns are numbered from zero. The spin samples use false for
up. The plotted examples illustrate an algorithm and its conventions.
No guarantee at depth eight or for two omissions is inferred.
-/

set_option autoImplicit false
namespace Paper.FigureOne
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
open Paper.ReviewIterate.Figures
noncomputable section

def shown : Finset (Site 8) := univ \
  {(0,6), (1,1), (2,3), (6,7)}

theorem picture :
    shown.card = 60 ∧ (5,4) ∈ shown ∧
      (retainedWindow shown 2 (5,4)).card = 20 ∧
      (retainedOld shown 2 (5,4)).card = 21 := by
  decide +kernel

theorem keep23 (S : Finset (Site 5)) (hS : S.card = 2) :
    (univ \ S).card = 23 := by
  rw [card_sdiff (subset_univ S), card_univ, hS]
  simp [Site]

def samples : Fin 3 → Fin 9 → Bool :=
  ![![false,false,true, true,false,false, false,true,false],
    ![true,false,true, false,true,true, true,false,true],
    ![false,true,false, false,false,true, true,false,true]]

theorem spins :
    ∑ j, signBit (samples 0 j) = 3 ∧
    ∑ j, signBit (samples 1 j) = -3 ∧
    ∑ j, signBit (samples 2 j) = 1 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  change (1:ℝ) + (1 + (-1 + (-1 + (1 + (1 + (1 + (-1 + (1 + 0)))))))) = 3 ∧
    (-1:ℝ) + (1 + (-1 + (1 + (-1 + (-1 + (-1 + (1 + (-1 + 0)))))))) = -3 ∧
    (1:ℝ) + (-1 + (1 + (1 + (1 + (-1 + (-1 + (1 + (-1 + 0)))))))) = 1
  norm_num

theorem empirical_mean :
    (fun i => majority (samples i)) = ![1,-1,1] ∧
      (∑ i, majority (samples i)) / 3 = 1 / 3 := by
  have h : (fun i => majority (samples i)) = ![1,-1,1] := by
    funext i
    fin_cases i <;> simp [majority,spins.1,spins.2.1,spins.2.2] <;> norm_num [Real.sign]
  refine ⟨h,?_⟩
  change (∑ i, (fun k => majority (samples k)) i) / 3 = 1 / 3
  rw [h]
  rw [Fin.sum_univ_three]
  change ((1:ℝ) + -1 + 1) / 3 = 1 / 3
  norm_num

variable {γ : ℝ}

theorem identical_rate (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    gammaEff (depolarizingChannel γ h₀ h₁) = γ ∧
    gammaEff (amplitudeDampingChannel γ h₀ h₁) = γ ∧
    (0 < γ → fillBias (depolarizingChannel γ h₀ h₁) = 1/2 ∧
      fillBias (amplitudeDampingChannel γ h₀ h₁) = 1) :=
  ⟨(table1_depolarizing h₀ h₁).1,(table1_amplitudeDamping h₀ h₁).1,
    fun h => ⟨(table1_depolarizing h₀ h₁).2 h, (table1_amplitudeDamping h₀ h₁).2 h⟩⟩

private theorem sqrt_squared {r : ℝ} (h : 0 ≤ r) :
    (Real.sqrt r : ℂ)^2 = r := by
  rw [sq,← Complex.ofReal_mul,Real.mul_self_sqrt h]

theorem damping_matrix (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (A : Mat Qubit) :
    applyChannel (amplitudeDampingChannel γ h₀ h₁) A =
      Matrix.of ![![A 0 0 + γ * A 1 1, (Real.sqrt (1-γ) : ℂ) * A 0 1],
        ![(Real.sqrt (1-γ) : ℂ) * A 1 0, (1 - (γ : ℂ)) * A 1 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [applyChannel, amplitudeDampingChannel, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.star_apply, Matrix.add_apply] <;> simp [Complex.star_def] <;>
    ring_nf <;> simp [sqrt_squared h₀,sqrt_squared (sub_nonneg.mpr h₁)] <;> ring

theorem fixed_points (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    applyChannel (amplitudeDampingChannel γ h₀ h₁) proj0 = proj0 ∧
    applyChannel (depolarizingChannel γ h₀ h₁) ((1/2 : ℂ) • (1 : Mat Qubit)) =
      (1/2 : ℂ) • (1 : Mat Qubit) := by
  rw [damping_matrix, BasisTrace.apply_depolarizing]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [proj0]
  · rw [Matrix.trace_smul, Matrix.trace_one,smul_eq_mul,smul_smul,← add_smul]
    simp only [Qubit, Fintype.card_fin, Nat.cast_ofNat]
    congr 1
    ring

end
end Paper.FigureOne
