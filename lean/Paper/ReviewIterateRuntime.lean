import Paper.EmpiricalFit
import Paper.EmpiricalResources
import Mathlib.Data.Matrix.Notation

/-!
# Exp8a. Regression and extrapolations from the archived decimal inputs

The input entries are milliseconds per interior site, already doubled
by the timing protocol. Lean checks the ordinary least squares results
and the conversion to sample times, including the nonintegral square
root used to predict the time at 5000 sites. Input timings are empirical.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Runtime
open Finset Paper.Empirical.Fit
noncomputable section

inductive Window where
  | one | two | three

abbrev Sample := Fin 9 → ℚ

def size : Sample := ![10,12,16,20,24,28,32,40,48]

def ms : Window → Sample
  | .one => ![33.41855915884177, 38.16330339759588, 52.59837582707405,
    65.28439403822024, 79.25506370762984, 92.8311791891853,
    105.64672450224559, 130.97481026003757, 156.05575187752643]
  | .two => ![38.799891248345375, 47.04449481020371, 62.82330801089605,
    78.61397943149011, 94.4399746755759, 110.56184116750956,
    126.3026911765337, 158.81522186100483, 190.27311323831478]
  | .three => ![49.643406023581825, 58.63609661658605, 78.07058344284694,
    97.35017673422892, 116.81922618299723, 135.9786493703723,
    155.6578033293287, 193.53296421468258, 231.21164925396442]

def reportedSlope : Window → ℚ
  | .one => 3.26
  | .two => 3.99
  | .three => 4.80

def reported48 : Window → ℚ
  | .one => 6.0
  | .two => 7.3
  | .three => 8.9

def reported5000 : Window → ℚ
  | .one => 19.3
  | .two => 23.4
  | .three => 28.4

def meanQ (f : Sample) : ℚ := (∑ i, f i) / 9

def varianceQ (f : Sample) : ℚ := ∑ i, (f i - meanQ f)^2

def slopeQ (w : Window) : ℚ :=
  (∑ i, (size i - meanQ size) * (ms w i - meanQ (ms w))) / varianceQ size

def offsetQ (w : Window) : ℚ := meanQ (ms w) - slopeQ w * meanQ size

def rSquaredQ (w : Window) : ℚ :=
  1 - (∑ i, (ms w i - (offsetQ w + slopeQ w * size i))^2) / varianceQ (ms w)

def forecastQ (w : Window) (side : ℚ) : ℚ :=
  5000 * (offsetQ w + slopeQ w * side) / 60000

def toReal (f : Sample) (j : Fin 9) : ℝ := f j

theorem mean_real (f : Sample) : avg (toReal f) = (meanQ f : ℝ) := by
  simp [avg,toReal,meanQ]

theorem variance_real (f : Sample) : spread (toReal f) = (varianceQ f : ℝ) := by
  simp only [spread,centered,mean_real,varianceQ,toReal,Rat.cast_sum,Rat.cast_pow,Rat.cast_sub]

theorem slope_real (w : Window) : slope (toReal size) (toReal (ms w)) = (slopeQ w : ℝ) := by
  simp only [slope,slopeQ,centered,mean_real,variance_real,toReal,Rat.cast_div,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_sub]

theorem offset_real (w : Window) : offset (toReal size) (toReal (ms w)) = (offsetQ w : ℝ) := by
  simp only [offset,offsetQ,slope_real,mean_real,Rat.cast_sub,Rat.cast_mul]

theorem rSquared_real (w : Window) :
    1 - (∑ i, residual (toReal size) (toReal (ms w)) i ^ 2) / spread (toReal (ms w)) =
      (rSquaredQ w : ℝ) := by
  simp only [residual,rSquaredQ,slope_real,offset_real,variance_real,toReal,Rat.cast_div,
    Rat.cast_sum,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_one]

theorem nondegenerate (w : Window) : 0 < spread (toReal size) ∧ 0 < spread (toReal (ms w)) := by
  rw [variance_real,variance_real]
  exact ⟨by exact_mod_cast (by decide +kernel : 0 < varianceQ size),
    by exact_mod_cast (show 0 < varianceQ (ms w) by cases w <;> decide +kernel)⟩

theorem intervals (w : Window) :
    reportedSlope w - 0.005 < slopeQ w ∧ slopeQ w < reportedSlope w + 0.005 ∧
    0.9995 < rSquaredQ w ∧
    reported48 w - 0.05 < 2304 * ms w 8 / 60000 ∧
    2304 * ms w 8 / 60000 < reported48 w + 0.05 ∧
    0 < slopeQ w ∧ reported5000 w - 0.05 < forecastQ w 70.710 ∧
    forecastQ w 70.711 < reported5000 w + 0.05 := by
  cases w <;> decide +kernel

theorem forecast (w : Window) :
    let a := slope (toReal size) (toReal (ms w))
    let b := offset (toReal size) (toReal (ms w))
    |5000 * (b + a * Real.sqrt 5000) / 60000 - (reported5000 w : ℝ)| < 0.05 := by
  dsimp only
  rw [slope_real,offset_real,abs_lt]
  obtain ⟨_,_,_,_,_,hp,hlo,hhi⟩ := intervals w
  have h₁ : (70.710:ℝ) < Real.sqrt 5000 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h₂ : Real.sqrt 5000 < (70.711:ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hp' : (0:ℝ) < slopeQ w := by exact_mod_cast hp
  have e₁ : (↑(reported5000 w - 0.05) : ℝ) < ↑(forecastQ w 70.710) := by exact_mod_cast hlo
  have e₂ : (↑(forecastQ w 70.711) : ℝ) < ↑(reported5000 w + 0.05) := by exact_mod_cast hhi
  norm_num [forecastQ] at e₁ e₂
  constructor
  · linarith only [e₁, mul_lt_mul_of_pos_left h₁ hp']
  · linarith only [e₂, mul_lt_mul_of_pos_left h₂ hp']

theorem last48 : (4.65:ℚ) < 2304 * 122.37289330611627 / 60000 ∧
    (2304:ℚ) * 122.37289330611627 / 60000 < 4.75 := by
  decide +kernel

/-- A displayed nonnegative time rounds to the listed tenth of a
millisecond. None of the supplied measurements lies on a rounding tie. -/
def rounds (time printed : ℚ) : Bool :=
  decide (printed - 0.05 < time ∧ time < printed + 0.05)

theorem table_four :
    rounds 19.242581600944202 19.2 = true ∧ rounds 23.883833239475887 23.9 = true ∧
    rounds (ms .one 0) 33.4 = true ∧ rounds (ms .one 1) 38.2 = true ∧
    rounds 19.851402069131534 19.9 = true ∧ rounds 27.260507146517437 27.3 = true ∧
    rounds (ms .two 0) 38.8 = true ∧ rounds (ms .two 1) 47.0 = true ∧
    rounds 20.231216835478943 20.2 = true ∧ rounds 37.749403777221836 37.7 = true ∧
    rounds (ms .three 0) 49.6 = true ∧ rounds (ms .three 1) 58.6 = true := by
  decide +kernel

theorem table_six :
    rounds 23.691465457280476 23.7 = true ∧ rounds 28.719179332256317 28.7 = true ∧
    rounds 40.84005393087864 40.8 = true ∧ rounds 43.50914526730776 43.5 = true ∧
    rounds 25.362476706504822 25.4 = true ∧ rounds 35.05576650301615 35.1 = true ∧
    rounds 42.91684397806724 42.9 = true ∧ 2^27 < (2:ℕ)^28 := by
  decide +kernel

theorem caption_sixteen :
    rounds (ms .one 2) 52.6 = true ∧ rounds (ms .two 2) 62.8 = true ∧
    rounds (ms .three 2) 78.1 = true := by
  decide +kernel

end
end Paper.ReviewIterate.Runtime
