import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact numerical implications of the depth-550 table in SM S11

The six rational pressure inputs below were obtained from verify_depth_550.py.
The contour counts and the estimates reducing swap histories to the scalar
inequalities are separate obligations. All arithmetic here is exact.
-/
set_option autoImplicit false

namespace Paper.DepthNumbers

inductive Band
  | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10

structure Row where
  a : ℚ
  p : ℚ
  τ : ℕ
  Y : ℚ
  C : ℚ
  Δ : ℚ

/-- Printed columns, with the unscaled lower endpoints. -/
def table : Band → Row
  | .b1  => ⟨10000,     32/100, 448, 14329,     4544/1000,  90/1000⟩
  | .b2  => ⟨18000,     49/100, 434, 29992,     4317/1000, 114/1000⟩
  | .b3  => ⟨30000,     86/100, 428, 41204,     4317/1000, 155/1000⟩
  | .b4  => ⟨50000,    129/100, 420, 63488,     4317/1000, 153/1000⟩
  | .b5  => ⟨100000,   170/100, 406, 137354,    4317/1000, 171/1000⟩
  | .b6  => ⟨250000,   210/100, 390, 335894,    4317/1000, 159/1000⟩
  | .b7  => ⟨1000000,  256/100, 366, 1296770,   4317/1000, 219/1000⟩
  | .b8  => ⟨4000000,  315/100, 342, 5035493,   4087/1000, 235/1000⟩
  | .b9  => ⟨20000000, 364/100, 316, 23319083,  4087/1000, 223/1000⟩
  | .b10 => ⟨100000000,420/100, 274, 294031942, 3859/1000, 159/1000⟩

def κ : ℚ := 363 / 5000

/-- The first τ - 2 steps of the six phases in S11. -/
def lastTheta (τ : ℕ) : ℚ :=
  if τ ≤ 130 then 867/1000 else if τ ≤ 206 then 954/1000 else
  if τ ≤ 274 then 1040/1000 else if τ ≤ 346 then 1127/1000 else
  if τ ≤ 434 then 1214/1000 else 1300/1000

def rate (τ : ℕ) : ℚ := κ * (550 - (τ : ℚ) - 9)

def wire (τ : ℕ) : ℚ :=
  let α := κ / (lastTheta τ + 2 * κ)
  let r := 1 - α
  403/1000 + (364/1000) / r *
    (1323 / (1320 * α * (1 + r^2)) + (1 + α) / (1320 * α^2))

def margin (r : Row) (Y : ℚ) : ℚ :=
  996/1000 * rate r.τ - wire r.τ * r.p -
    min (15 / (379/100)) (15 * 6000 / r.a) - (Y - 2100) / r.a

/-- Using even the printed Y bound, the wire costs and margins hold. -/
theorem table_certificate (b : Band) :
    let r := table b
    0 < r.a ∧ 2100 ≤ r.Y ∧ 15 ≤ 379/100 * rate r.τ ∧
    wire r.τ < r.C ∧ r.Δ < margin r r.Y ∧ 9004/100000 < margin r r.Y := by
  cases b <;> decide +kernel

/-- The power comparison used in extending the six phases to larger depths. -/
def powerTest (τ : ℕ) : Prop :=
  4 + (1/5 : ℚ) * (τ : ℚ) * κ / (867/1000)^2 <
    9/10 * (τ * κ / (lastTheta τ + 2 * κ + 1/5))

theorem table_power_test (b : Band) : powerTest (table b).τ := by
  cases b <;> unfold powerTest <;> decide +kernel

theorem empty_boundary_numbers :
    powerTest 486 ∧ 379/100 * rate 486 = 1513347/100000 := by
  unfold powerTest
  decide +kernel

def pressure (θ : ℚ) : ℚ :=
  if θ = 867/1000 then 991167175660088634004968703017 / 2500000000000000000
  else if θ = 954/1000 then 9037870463737844707582231977 / 5000000000000000000
  else if θ = 1040/1000 then 213615296637802790025426789 / 10000000000000000000
  else if θ = 1127/1000 then 2653396700153395265999157 / 10000000000000000000
  else if θ = 1214/1000 then 10993102065103525829589 / 5000000000000000000
  else 87294735670768680841 / 1250000000000000000

def phase (θ : ℚ) (n : ℕ) (Y : ℚ) : ℚ :=
  pressure θ + (Y - pressure θ) * (θ / (θ + 2 * κ)) ^ n

def baseline (τ : ℕ) : ℚ :=
  let n := (τ - 2) / 2
  let Y := 361/1000 * (487872000 : ℚ)^2
  let Y := phase (867/1000) (min n 64) Y
  let Y := phase (954/1000) (min (n - 64) 38) Y
  let Y := phase (1040/1000) (min (n - 102) 34) Y
  let Y := phase (1127/1000) (min (n - 136) 36) Y
  let Y := phase (1214/1000) (min (n - 172) 44) Y
  phase (1300/1000) (min (n - 216) 26) Y

theorem empty_baseline : baseline 486 < 1977 := by decide +kernel

theorem table_baseline (b : Band) :
    let r := table b
    10 * pressure (lastTheta r.τ) < baseline r.τ ∧ baseline r.τ < r.Y ∧
    90064/1000000 < margin r (baseline r.τ) := by
  cases b <;> decide +kernel


/-- On one phase, the closed formula is an iteration of the pair update. -/
theorem phase_succ (θ Y : ℚ) (n : ℕ) :
    phase θ (n+1) Y = pressure θ +
      (phase θ n Y - pressure θ) * (θ / (θ + 2*κ)) := by
  simp [phase, pow_succ, mul_assoc]

theorem table_Y_lower (b : Band) : 2100 ≤ baseline (table b).τ := by
  cases b <;> decide +kernel

theorem empty_pressure : 10 * pressure (lastTheta 486) < baseline 486 := by
  decide +kernel

/-- Ceiling the number of pairs consumes at most two extra layers.
The subtraction on the left is in the reals. -/
theorem depth_rate (d τ : ℕ) (hd : 550 ≤ d) :
    let x := (d : ℝ) / 550
    let τ' := 2 * ⌈x * τ / 2⌉₊
    x * τ ≤ (τ' : ℝ) ∧ (τ' : ℝ) < x * τ + 2 ∧
    x * (rate τ : ℝ) ≤ (κ : ℝ) * ((d : ℝ) - τ' - 7) := by
  dsimp
  have hd' : (550 : ℝ) ≤ d := by exact_mod_cast hd
  have hl := Nat.le_ceil ((d : ℝ) / 550 * τ / 2)
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) / 550 * τ / 2 by positivity)
  unfold rate κ
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem charge {a F h l : ℝ} (ha : 0 < a) (hF : a ≤ F)
    (hh : h ≤ 6000) (hl : 15 ≤ 379/100*l) :
    15*h - l*(max (996/1000*F) (379/100*h) - 996/1000*F) ≤
      min (15/(379/100)) (15*6000/a) * F := by
  have hf := ha.le.trans hF
  have hu := le_max_left (996/1000*F) (379/100*h)
  have hv := le_max_right (996/1000*F) (379/100*h)
  rw [min_mul_of_nonneg _ _ hf]
  apply le_min
  · have hl' : 15/(379/100) ≤ l := by linarith
    linarith only [hf, hv, mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr hu)]
  · have hc := mul_le_mul_of_nonneg_left hF (show 0 ≤ 15*6000/a by positivity)
    rw [div_mul_cancel₀ _ ha.ne'] at hc
    linarith only [hh, hc, mul_nonneg (show 0 ≤ l by linarith) (sub_nonneg.mpr hu)]

/-- The final nonempty-boundary comparison in (sm:depth-margin), retaining
the common margin. The lower endpoint assumption also covers scaled rows. -/
theorem one_copy_bound (b : Band) {F h x : ℝ} (hx : 1 ≤ x)
    (hF : ((table b).a : ℝ) ≤ F) (hh : h ≤ 6000) :
    let r := table b
    (baseline r.τ : ℝ) + x * ((wire r.τ : ℝ) * r.p * F -
      (rate r.τ : ℝ) * max (996/1000*F) (379/100*h)) ≤
    x * (2100 - 15*h - 90064/1000000 * F) := by
  let r := table b
  have ha : (0 : ℝ) < r.a := by exact_mod_cast (table_certificate b).1
  have hl : (15 : ℝ) ≤ 379/100*(rate r.τ : ℝ) := by
    have tmp := (Rat.cast_le (K := ℝ)).mpr (table_certificate b).2.2.1
    push_cast at tmp
    exact tmp
  have hy : (2100 : ℝ) ≤ baseline r.τ := by exact_mod_cast table_Y_lower b
  have hm : (90064/1000000 : ℝ) < (margin r (baseline r.τ) : ℝ) := by
    have tmp := (Rat.cast_lt (K := ℝ)).mpr (table_baseline b).2.2
    push_cast at tmp
    exact tmp
  unfold margin at hm
  push_cast at hm
  have hq := charge ha hF hh hl
  have hyF := mul_le_mul_of_nonneg_left hF
    (div_nonneg (sub_nonneg.mpr hy) ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at hyF
  have hs : (baseline r.τ : ℝ) + (wire r.τ : ℝ) * r.p * F -
      (rate r.τ : ℝ) * max (996/1000*F) (379/100*h) ≤
      2100 - 15*h - 90064/1000000 * F := by
    linarith only [hq, hyF, mul_le_mul_of_nonneg_right hm.le (ha.le.trans hF)]
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ x by linarith),
    le_mul_of_one_le_left (show 0 ≤ (baseline r.τ : ℝ) by linarith) hx]


theorem empty_one_copy_bound {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) :
    (baseline 486 : ℝ) - x * ((rate 486 : ℝ) * (379/100*h)) ≤
    x * (2100 - 15*h) := by
  have hy : (baseline 486 : ℝ) < 1977 := by exact_mod_cast empty_baseline
  have hs : (15 : ℝ) ≤ 379/100 * (rate 486 : ℝ) := by
    unfold rate κ
    norm_num
  have hx' : 0 ≤ x := by linarith
  linarith only [hy, hx, mul_le_mul_of_nonneg_right hs (mul_nonneg hx' hh)]

/-- Exact real logarithms in the loss from the two-copy expansion.
Use the tangent bound for log near 15 · 6000⁴ / (2³¹ · exp(16)). -/
theorem joint_exponent :
    (15/16 - Real.log 2) * 6000 - 5 * 2200 / 8 -
      Real.log 15 - 4 * Real.log 6000 > 5361/100 := by
  let t : ℝ := 271828/100000
  have ht : 0 < t := by unfold t; norm_num
  have hlog : Real.log t ≤ 1 :=
    Real.log_le_iff_le_exp ht |>.mpr (by
      apply le_trans _ Real.exp_one_gt_d9.le
      unfold t
      norm_num)
  have hu := Real.log_le_sub_one_of_pos
    (show 0 < (15 : ℝ) * 6000^4 / (2^31 * t^16) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hu
  have hr : (15 : ℝ) * 6000^4 / (2^31 * t^16) - 1 < 19/1000 := by
    unfold t
    norm_num
  have h := hu.trans_lt hr
  have htwo := Real.log_two_lt_d9
  norm_num only [Nat.cast_ofNat] at h hlog htwo
  linarith only [h, hlog, htwo]

end Paper.DepthNumbers
