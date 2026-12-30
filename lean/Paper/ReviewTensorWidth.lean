import Paper.ReviewTensorCut
import Paper.ArticleWindow
import Paper.TensorChainBudget

/-!
# Arithmetic bound at the literal ceiling in the article

This also covers the full-history branch, before encoding the numerical
input or choosing a larger computable integer width.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset Real FinalLayer Paper.Circuit Paper.Sampler
open Paper.TensorChain Paper.CycleColumns Paper.CycleCircuit
open Paper.ArticleWindow (cutoff)

variable {σ : ℕ → Fin 4} {L d : ℕ} {C c ε : ℝ}

theorem full_switch (U : Gates σ L d) (T : Finset (Site L))
    (h : L / 4 < ⌈log (4*C*↑(L*L)/ε)/c⌉₊) :
    let w := cutoff L C c ε
    w = L ∧ exactLaw U T w = marginalDist (born σ L d U) T ∧
      ∀ i : Site L, height w d i ≤ L ∧ L < 4*⌈log (4*C*↑(L*L)/ε)/c⌉₊ := by
  intro w
  have hw : w = L := by simp only [w, ArticleWindow.cutoff, AdaptiveWindow.window, if_neg (not_le.mpr h)]
  rw [hw]
  exact ⟨rfl, funext (exact_full_history U T L le_rfl),
    fun i => ⟨height_le_L L d i, by omega⟩⟩

private theorem scale_factor (hL : 1 ≤ L) (hC : 1 ≤ C) (hc : 0 < c)
    (hε : 0 < ε) (hε' : ε ≤ 1) (d : ℕ) :
    let w := cutoff L C c ε
    (2 : ℝ)^(60*d*(w+d)) ≤
      exp (60 * log 2 * d * (5 + 2*d)) *
      (4*C*↑(L*L)/ε)^⌈60 * log 2 * d * (4 * c⁻¹)⌉₊ := by
  intro w
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  have hx : 1 ≤ 4*C*↑(L*L)/ε := by
    rw [le_div_iff₀ hε, one_mul]
    exact hε'.trans (one_le_mul_of_one_le_of_one_le (by linarith) hn)
  have hln : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h := AdaptiveWindow.strip_factor (a := 60 * log 2) (by positivity)
    (inv_nonneg.mpr hc.le) hx L d
  have hw : AdaptiveWindow.window L (c⁻¹ * log (4*C*↑(L*L)/ε)) = w := by
    rw [mul_comm, ← div_eq_mul_inv]
    rfl
  rw [hw] at h
  refine le_trans ?_ h
  have he := exp_nat_mul (log 2) (60*d*(w+d))
  rw [exp_log (by norm_num : (0:ℝ) < 2)] at he
  rw [← he, exp_le_exp]
  push_cast
  rw [show 60 * (d:ℝ) * (w + (d:ℝ)) * log 2 =
    60 * log 2 * d * (w + (d:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) d)]) (by positivity)

/-- The exponent and multiplier are independent of the circuit, retained
set, and the records generated adaptively during the sweep. -/
theorem exact_cutoff_work (hL : 1 ≤ L) (hd : 1 ≤ d) (hC : 1 ≤ C)
    (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 1) (U : Gates σ L d)
    (T : Finset (Site L)) (records : Site L → Site L → Bool) (outcomes : Site L → Bool) :
    let w := cutoff L C c ε
    let degree := ⌈60 * log 2 * d * (4 * c⁻¹)⌉₊
    let factor := exp (60 * log 2 * d * (5 + 2*d))
    (exactWork U T w records outcomes : ℝ) ≤
      ↑(L*L) * (2 * ((L + (2:ℝ)) * (factor * (4*C*↑(L*L)/ε)^degree)) + 2) := by
  intro w degree factor
  refine (Nat.cast_le.mpr (exactWork_exponential U T w records outcomes hd)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_mul]
  exact scale_factor hL hC hc hε hε' d

end
end Paper.ReviewTensor
