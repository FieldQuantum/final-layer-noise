import Paper.ReviewIterateRounding
import Mathlib.Data.Matrix.Notation

/-!
# Figure 3. Hardware decay estimates from the reproduced mean products

The input means are circuit averages of products of patchwise XEB scores,
rounded at twelve decimal places. The bounds hold throughout the resulting
rounding intervals. They quantify arithmetic uncertainty in a fitted model.
They give no statistical confidence interval for the hardware.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Hardware
open Regression Rounding Paper.Empirical.Fit

def ustc : Fin 6 → ℕ := ![12,16,20,24,28,32]

def scores31 : Fin 6 → ℕ :=
  ![210132654291,171432723231,109146742377,78969741769,57821467948,42221895128]

def ustc83 : Fin 10 → ℕ := ![12,16,18,20,22,24,26,28,30,32]

def scores83 : Fin 10 → ℕ :=
  ![23591966261,9954630807,6290241010,4061586041,2530688728,
    1696142194,1083250168,700659867,467776052,296323804]

def sycamore : Fin 9 → ℕ := ![8,12,16,20,24,28,32,36,40]

def scores67 : Fin 9 → ℕ :=
  ![107482127603,52271653978,23538413337,11951785352,5507258211,
    2853077682,1364015811,713567944,303612471]

theorem check31 : Certified ustc scores31 1086449621 1086449622 (10^9) := by
  decide +kernel

theorem check83 : Certified ustc83 scores83 1244617854 1244617855 (10^9) := by
  decide +kernel

theorem check67 : Certified sycamore scores67 1198654836 1198654837 (10^9) := by
  decide +kernel

theorem rate31 {v : Fin 6 → ℝ} (hv : Within scores31 (10^12) v) :
    0.07957075 < decay (axis ustc) v ∧ decay (axis ustc) v < 0.07957077 := by
  obtain ⟨hl,hu⟩ := interval check31 (by decide) hv
  exact ⟨lt_of_lt_of_le (by norm_num) hl, lt_of_le_of_lt hu (by norm_num)⟩

theorem rate83 {v : Fin 10 → ℝ} (hv : Within scores83 (10^12) v) :
    0.19654053 < decay (axis ustc83) v ∧ decay (axis ustc83) v < 0.19654054 := by
  obtain ⟨hl,hu⟩ := interval check83 (by decide) hv
  exact ⟨lt_of_lt_of_le (by norm_num) hl, lt_of_le_of_lt hu (by norm_num)⟩

theorem rate67 {v : Fin 9 → ℝ} (hv : Within scores67 (10^12) v) :
    0.16573147 < decay (axis sycamore) v ∧ decay (axis sycamore) v < 0.16573148 := by
  obtain ⟨hl,hu⟩ := interval check67 (by decide) hv
  exact ⟨lt_of_lt_of_le (by norm_num) hl, lt_of_le_of_lt hu (by norm_num)⟩

/-- Rates in percentage points. Each reported value is accurate to the
nearest tenth of a percentage point for the displayed mean products. -/
theorem percentages :
    |100 * decay (axis ustc) (means scores31 (10^12)) - 8.0| < 0.05 ∧
    |100 * decay (axis ustc83) (means scores83 (10^12)) - 19.7| < 0.05 ∧
    |100 * decay (axis sycamore) (means scores67 (10^12)) - 16.6| < 0.05 := by
  obtain ⟨hl,hu⟩ := rate31 (within_self scores31 _)
  obtain ⟨hl',hu'⟩ := rate83 (within_self scores83 _)
  obtain ⟨hl'',hu''⟩ := rate67 (within_self scores67 _)
  exact ⟨abs_lt.mpr ⟨by linarith only [hl],by linarith only [hu]⟩,
    abs_lt.mpr ⟨by linarith only [hl'],by linarith only [hu']⟩,
    abs_lt.mpr ⟨by linarith only [hl''],by linarith only [hu'']⟩⟩

end Paper.ReviewIterate.Hardware
