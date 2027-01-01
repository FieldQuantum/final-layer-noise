import Paper.ReviewIterateRegression
import Mathlib.Data.Matrix.Notation

/-!
# SM S10. Four regressions on the measured Haar strip means

The depth-eight inputs are the width-six means from Exp7a. The depth-six
inputs are width-four means from Exp6. All decimal encodings are exact
multiples of 10 to the power minus eighteen. The logarithms and the
least-squares slopes are computed over the reals.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Strips
open Regression Finset Real

inductive Strip where
  | d8a | d8b | d6a | d6b

def last : Strip → ℕ
  | .d8a | .d8b => 5
  | .d6a => 7
  | .d6b => 6

abbrev Vec (s : Strip) := Fin (last s+1) → ℕ

def k : (s : Strip) → Vec s
  | .d8a => ![0,1,2,4,6,8]
  | .d8b => ![0,1,2,4,6,8]
  | .d6a => ![0,1,2,4,8,12,16,24]
  | .d6b => ![0,2,4,8,12,16,24]

def values : (s : Strip) → Vec s
  | .d8a => ![134811749343828900, 103643555697815660, 79363961762001250,
              44075792714984360, 24245788387355860, 14417051331936763]
  | .d8b => ![141857804795235800, 112066526410340540, 89466763117666600,
              48990829970918690, 32002361886072110, 20187822767179640]
  | .d6a => ![88582096388655500, 79195437181942370, 70192556700591190, 57117755349412990,
              39712866136638110, 30255391208717190, 21657314384016800, 14288918649581974]
  | .d6b => ![84604580548973640, 64562268368600100, 51305140479216360, 33877073940514040,
              24937991902360363, 18672176563865918, 11280090538087246]

def lower : Strip → ℕ
  | .d8a => 132747187
  | .d8b => 128057593
  | .d6a => 108030377
  | .d6b => 108671444

theorem valid (s : Strip) : Cert (k s) (values s) (lower s) (lower s + 1) (10^8) := by
  cases s <;> decide +kernel

theorem decreasing (s : Strip) :
    StrictMono (k s) ∧ StrictAnti (means (values s) (10^18)) := by
  have h : ∀ i j, i < j → k s i < k s j ∧ values s j < values s i := by
    cases s <;> decide +kernel
  exact ⟨fun _ _ hij => (h _ _ hij).1, fun _ _ hij =>
    div_lt_div_of_pos_right (by exact_mod_cast (h _ _ hij).2) (by positivity)⟩

/-- Negative slopes rounded to the nearest millionth. -/
def rounded : Strip → ℚ
  | .d8a => 0.283276
  | .d8b => 0.247310
  | .d6a => 0.077242
  | .d6b => 0.083159

def series (z : ℚ) := ∑ m ∈ range 10, z ^ m / m.factorial

def tail (z : ℚ) := z ^ 10 * (11 / (Nat.factorial 10 * 10 : ℚ))

private theorem exp_interval {z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (↑(series z - tail z) : ℝ) ≤ exp z ∧ exp z ≤ (↑(series z + tail z) : ℝ) := by
  have hz₀ : (0:ℝ) ≤ z := by exact_mod_cast hz
  have h := Real.exp_bound (x:=(z:ℝ))
    (by rw [abs_of_nonneg hz₀]; exact_mod_cast hz') (n:=10) (by decide)
  rw [abs_of_nonneg hz₀] at h
  have h' : |exp z - (series z:ℝ)| ≤ (tail z : ℝ) := by
    simp only [series,tail,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_mul,Rat.cast_ofNat]
    exact h
  rw [Rat.cast_sub,Rat.cast_add]
  exact ⟨by linarith [(abs_le.mp h').1],by linarith [(abs_le.mp h').2]⟩

private theorem rounded_bounds (s : Strip) :
    let z := rounded s - 0.0000005
    let w := rounded s + 0.0000005
    0 ≤ z ∧ z ≤ 1 ∧ 0 ≤ w ∧ w ≤ 1 ∧
    series z + tail z < (lower s:ℚ) / (10^8:ℚ) ∧
    ((lower s + 1 : ℕ) : ℚ) / (10^8:ℚ) < series w - tail w := by
  cases s <;> decide +kernel

theorem coefficients (s : Strip) :
    |coeff (k s) (values s) (10^18) - (rounded s:ℝ)| < 0.0000005 := by
  obtain ⟨hl,hu⟩ := log_bounds (show 0 < 10^18 by decide) (valid s)
  obtain ⟨hz,hz',hw,hw',h₁,h₂⟩ := rounded_bounds s
  have ht := (exp_interval hz hz').2
  have ht' := (exp_interval hw hw').1
  have hp := (valid s).2.2.1
  have h₃ : exp (↑(rounded s - 0.0000005 : ℚ)) < (lower s:ℝ) / (↑(10^8:ℕ)) :=
    lt_of_le_of_lt ht (by
      have hc := (Rat.cast_lt (K:=ℝ)).mpr h₁
      norm_num at hc ⊢
      exact hc)
  have h₄ : (↑(lower s + 1 : ℕ) : ℝ) / (↑(10^8:ℕ)) <
      exp (↑(rounded s + 0.0000005 : ℚ)) :=
    lt_of_lt_of_le (by
      have hc := (Rat.cast_lt (K:=ℝ)).mpr h₂
      norm_num at hc ⊢
      exact hc) ht'
  have h₅ := log_lt_log (exp_pos _) h₃
  have h₆ := log_lt_log (by positivity) h₄
  rw [log_exp] at h₅ h₆
  norm_num only [Rat.cast_sub,Rat.cast_add,Rat.cast_ofScientific] at h₅ h₆
  exact abs_lt.mpr ⟨by linarith only [hl,h₅],by linarith only [hu,h₆]⟩

end Paper.ReviewIterate.Strips
