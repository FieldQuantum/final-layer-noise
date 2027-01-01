import Paper.ReviewWholePair

/-!
# The two S3 shape sums before fixing a distance rate

The long-component ratio is small enough for exp(-1), as well as the
one-half bound in the displayed series. Keeping this slack gives the
physical band comparison its unit distance rate, without reducing the
logarithmic rate of the unread-block term.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset Real FinalLayer
open Paper.CycleCircuit (separate)
open Paper.ReviewWhole (long_series exp_short near_bound small_activity beta allNear)
noncomputable section

variable {n R : ℕ} {z q e : ℝ} {P : Finset Point}

theorem distance_series (hz : 0 ≤ z) (hu : 64*√z ≤ 1/64) (R : ℕ) :
    (64*z)^R / (1-64*z) ≤ 2 * exp (-(R:ℝ)) := by
  have hsq := Real.sq_sqrt hz
  have hm : z ≤ √z := by nlinarith [Real.sqrt_nonneg z]
  have he : (1:ℝ)/64 ≤ exp (-1) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos 1)]
    linarith [exp_one_lt_d9]
  have hr : 64*z ≤ exp (-1) := le_trans (by linarith : 64*z ≤ 1/64) he
  have ht := pow_le_pow_left₀ (by positivity) hr R
  rw [←exp_nat_mul,mul_neg_one] at ht
  rw [div_le_iff₀ (by linarith)]
  have hmult := mul_le_mul_of_nonneg_right (show 64*z ≤ 1/2 by linarith) (exp_pos (-(R:ℝ))).le
  exact ht.trans (by linarith only [hmult])

theorem long_bound (hz : 0 ≤ z) (hu : 64*z ≤ 1/2) (ht : 64*√z ≤ 1/64)
    (h : 2*(n:ℝ)^2 * exp (-(R:ℝ)) ≤ 1) :
    partitionZ (grid n) (truth (largeEvent R)) z ≤ 4*(n:ℝ)^2 * exp (-(R:ℝ)) := by
  have hx := mul_le_mul_of_nonneg_left (distance_series hz ht R) (sq_nonneg (n:ℝ))
  rw [mul_left_comm,← mul_assoc] at hx
  refine (long_series n R hz hu).trans ((sub_le_sub (exp_le_exp.mpr hx) le_rfl).trans ?_)
  exact (exp_short (by positivity) h).trans_eq (by ring)

/-- First absorb the mixed term using the short-family sum. Only after
that use the long-component estimate, or the unit bound at short spans. -/
theorem two_shapes (hq : 0 < q) (hq' : q ≤ exp (-49)) (hs : separate P) (he : e ≤ 1)
    (hc : let X := partitionZ (grid n) (truth (largeEvent R)) (√(2*q))
          let Y := partitionZ (grid n) (truth (allNear P)) (√(2*q))
          e ≤ 4 * (X + Y + X*Y)) :
    let z := √(2*q)
    let X := partitionZ (grid n) (truth (largeEvent R)) z
    let Y := partitionZ (grid n) (truth (allNear P)) z
    e ≤ 4 * (2*X + Y) ∧
    e ≤ 32 * ((n:ℝ)^2 * exp (-(R:ℝ)) + exp (-beta z * P.card)) := by
  intro z X Y
  obtain ⟨hz,_,hl,ht,hb⟩ := small_activity hq hq'
  have hX : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have hY : Y ≤ exp (-beta z * P.card) := near_bound (grid n) hs hz (by linarith) ht hb
  have hu := hY.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by change -beta (√(2*q)) ≤ 0; linarith) (by positivity)))
  change e ≤ 4 * (X + Y + X*Y) at hc
  have ha : e ≤ 4 * (2*X + Y) := by linarith only [hc,mul_le_of_le_one_right hX hu]
  refine ⟨ha,?_⟩
  by_cases h : 2*(n:ℝ)^2 * exp (-(R:ℝ)) ≤ 1
  · have hx : X ≤ 4*(n:ℝ)^2 * exp (-(R:ℝ)) := long_bound hz.le hl ht h
    linarith only [ha,hx,hY,exp_pos (-beta z * P.card)]
  linarith only [he,h,exp_pos (-beta z * P.card)]

end
end Paper.RouteRectangles
