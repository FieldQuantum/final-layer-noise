import Paper.RotationTableDefs

/-!
# Signed rounding and exact arithmetic for output rotations

The integer product and sum have one common denominator. Euclidean division
gives a deterministic bound for both signs and for points on a rounding tie.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.IntegerQuery Paper.GatePrecision
noncomputable section

/-- Nearest-integer division with either sign of numerator. -/
theorem nearest_bound {h : ℤ} (hh : 0 < h) (t : ℤ) :
    |t - 2*h*nearest h t| ≤ h := by
  have h2 : (0 : ℤ) < 2*h := by positivity
  have h0 := Int.emod_nonneg (t+h) h2.ne'
  have h1 := Int.emod_lt_of_pos (t+h) h2
  have he := Int.emod_add_ediv (t+h) (2*h)
  rw [abs_le]
  unfold nearest
  constructor <;> linarith

theorem nearest_real {h : ℤ} (hh : 0 < h) (t : ℤ) {u : ℝ} (hu : 0 < u) :
    |(t : ℝ) / (2*h*u) - (nearest h t : ℝ) / u| ≤ 1 / (2*u) := by
  have hpos : 0 < (h : ℝ) := by exact_mod_cast hh
  have hb : |(t : ℝ) - 2*h*(nearest h t : ℝ)| ≤ h := by
    exact_mod_cast nearest_bound hh t
  have hden : 0 < 2*(h : ℝ)*u := by positivity
  rw [show (t : ℝ) / (2*h*u) - (nearest h t : ℝ) / u =
      ((t : ℝ) - 2*h*(nearest h t : ℝ)) / (2*h*u) by field_simp; ring,
    abs_div, abs_of_pos hden]
  refine (div_le_div_of_nonneg_right hb hden.le).trans_eq ?_
  field_simp
  ring

/-- Real or imaginary component of the final rounded entry. -/
theorem component_error (r : ℕ) (t : ℤ) :
    |(t : ℝ) / 2^(3*(r+11)) - (nearest (2^(2*r+31)) t : ℝ) / 2^(r+1)| ≤
      1 / 2^(r+2) := by
  have h := nearest_real (show (0 : ℤ) < 2^(2*r+31) by positivity) t
    (show (0 : ℝ) < 2^(r+1) by positivity)
  have hden : (2 : ℝ) * ((2 : ℤ)^(2*r+31) : ℤ) * 2^(r+1) = 2^(3*(r+11)) := by
    rw [Int.cast_pow, Int.cast_ofNat, ← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hden, ← pow_succ'] at h
  exact h

/-- Rounding consumes at most half the allowed complex entry error. -/
theorem reduce_error (r : ℕ) (t : Pair) :
    ‖scaled (3*(r+11)) t - decoded r (reduce r t)‖ ≤ 1 / (2 : ℝ)^(r+1) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add (component_error r t.1) (component_error r t.2)).trans
  rw [show r+2 = (r+1)+1 by rfl, pow_succ (2 : ℝ) (r+1)]
  exact le_of_eq (by field_simp; ring)

theorem scaled_mul (j k : ℕ) (x y : Pair) :
    scaled (j+k) (IntegerQuery.mul x y) = scaled j x * scaled k y := by
  apply Complex.ext <;>
    simp [scaled, IntegerQuery.mul, Complex.mul_re, Complex.mul_im, pow_add] <;>
    field_simp

theorem scaled_sum (j : ℕ) (f : EdgeSpace → Pair) :
    scaled j (∑ c, f c) = ∑ c, scaled j (f c) := by
  apply Complex.ext <;>
    simp [scaled, Complex.re_sum, Complex.im_sum, Prod.fst_sum, Prod.snd_sum, Finset.sum_div]

/-- Exact evaluation of the accumulated integer numerator. -/
theorem numerator_eq (r : ℕ) (x y : SingleCode) (z : Code) (a b : EdgeSpace) :
    scaled (3*(r+1)) (numerator x y z a b) =
      ∑ c : EdgeSpace, decoded r (x a.1 c.1) * decoded r (y a.2 c.2) * coeff r z c b := by
  rw [numerator, scaled_sum]
  apply sum_congr rfl
  intro c _
  rw [show 3*(r+1) = (r+1)+(r+1)+(r+1) by omega, scaled_mul, scaled_mul]
  rfl

end
end Paper.RotationTable
