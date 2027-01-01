import Paper.NewMethodsWindow
import Paper.ReviewTensorWidth
import Paper.OperationalCostResult

/-!
# The literal arXiv width, including the switch to full history

SM S1–S2 use the same coefficient for the two logarithms in the loss
and window thresholds. The exact ceiling below is supplied as an integer.
The executable binary-input program can instead compute a dominating
integer width. Neither program needs a real logarithm as a machine gate.
-/

set_option autoImplicit false
namespace Paper.NewCost
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.Sampler
open Paper.CycleCircuit Paper.CyclePrecision Paper.ChannelsConcrete
open Paper.CycleColumns Paper.TensorChain
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (allowance request rows rows_le digitFactor)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} {Z ε : ℝ}

open Paper.NewMethods (printed)

theorem full (U : Gates σ L d) (R : Finset (Site L))
    (h : L / 4 < ⌈Z * log (2 * ↑(L * L) / ε)⌉₊) :
    let w := printed L Z ε
    w = L ∧ exactLaw U R w = marginalDist (born σ L d U) R ∧
      ∀ i : Site L, height w d i ≤ L ∧ L < 4 * ⌈Z * log (2 * ↑(L * L) / ε)⌉₊ := by
  intro w
  have hw : w = L := if_neg (not_le.mpr h)
  rw [hw]
  exact ⟨rfl, funext (exact_full_history U R L le_rfl),
    fun i => ⟨height_le_L L d i, by omega⟩⟩

private theorem strip_cost (m d w : ℕ) :
    (2 : ℝ) ^ (m*d*(w+d)) ≤ exp ((m:ℝ) * log 2 * d * ((w:ℝ) + 2*d + 1)) := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have he := exp_nat_mul (log 2) (m*d*(w+d))
  rw [exp_log (by norm_num : (0 : ℝ) < 2)] at he
  rw [← he, exp_le_exp, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    mul_right_comm _ _ (log 2), mul_right_comm _ (d:ℝ) (log 2)]
  exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) d)]) (by positivity)

/-- Explicit polynomial majorant for the strip factor, with no lower
bound on the loss. This is an arithmetic or bit-work multiplier. -/
theorem strip (hL : 1 ≤ L) (hZ : 0 ≤ Z) (hε : 0 < ε) (hε' : ε ≤ 1) (d m : ℕ) :
    let w := printed L Z ε
    let a := (m : ℝ) * log 2
    let x := (2:ℝ) * ↑(L*L) / ε
    (2 : ℝ) ^ (m*d*(w+d)) ≤
      exp (a * ↑d * (5 + 2*↑d)) * x ^ ⌈a * ↑d * (4 * Z)⌉₊ := by
  intro w a x
  have hn : (1 : ℝ) ≤ ↑(L * L) := by exact_mod_cast Nat.mul_pos hL hL
  have hx : 1 ≤ x := (le_div_iff₀ hε).mpr (by linarith)
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hl
  have h := AdaptiveWindow.strip_factor ha hZ hx L d
  exact (strip_cost m d w).trans h

/-- For every retained set and adaptive history, all ideal contractions,
both outcomes at each site, have this total scalar arithmetic cost. -/
theorem arithmetic (hL : 1 ≤ L) (hd : 1 ≤ d) (hZ : 0 ≤ Z) (hε : 0 < ε) (hε' : ε ≤ 1)
    (U : Gates σ L d) (R : Finset (Site L)) (histories : Site L → Site L → Bool)
    (outcomes : Site L → Bool) :
    let w := printed L Z ε
    let degree := ⌈60 * log 2 * d * (4 * Z)⌉₊
    let factor := exp (60 * log 2 * d * (5 + 2*d))
    (exactWork U R w histories outcomes : ℝ) ≤
      ↑(L*L) * (2 * ((L + (2:ℝ)) * (factor * (2*↑(L*L)/ε)^degree)) + 2) := by
  intro w degree factor
  refine (Nat.cast_le.mpr (exactWork_exponential U R w histories outcomes hd)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_mul]
  simpa only [Nat.cast_ofNat] using strip hL hZ hε hε' d 60

end
end Paper.NewCost
