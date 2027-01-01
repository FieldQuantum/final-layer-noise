import Paper.DepthNumbers
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Uniform forward schedule at all depths in SM S11

The real shift of each of the six rational temperatures is treated analytically.
The comparison is made directly on the affine updates without differentiating.
The unshifted baselines and pressure inputs are those in Paper.DepthNumbers.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthNumbers Real Finset
noncomputable section

/-- Exactly the lengths which can occur in a stopped rectangle. -/
def Admissible (τ : ℕ) : Prop := τ = 486 ∨ ∃ b, τ = (table b).τ

theorem Admissible.range {τ : ℕ} (h : Admissible τ) :
    274 ≤ τ ∧ τ ≤ 486 ∧ τ % 2 = 0 := by
  rcases h with rfl | ⟨b, rfl⟩
  · decide
  cases b <;> decide

theorem Admissible.power {τ : ℕ} (h : Admissible τ) : powerTest τ := by
  rcases h with rfl | ⟨b, rfl⟩
  · exact empty_boundary_numbers.1
  · exact table_power_test b

theorem Admissible.pressure_small {τ : ℕ} (h : Admissible τ) :
    10 * pressure (lastTheta τ) < baseline τ := by
  rcases h with rfl | ⟨b, rfl⟩
  · exact empty_pressure
  · exact (table_baseline b).1

theorem kappa_pos : (0:ℝ) < κ := by unfold κ; norm_num

theorem pressure_pos (θ : ℚ) : (0:ℝ) < pressure θ := by
  unfold pressure
  split_ifs <;> norm_num

theorem last_theta_range (τ : ℕ) :
    (867/1000:ℝ) ≤ lastTheta τ ∧ (lastTheta τ : ℝ) ≤ 13/10 := by
  unfold lastTheta
  split_ifs <;> norm_num

def shift (x : ℝ) : ℝ := 1/5 * log x

theorem shift_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ shift x :=
  mul_nonneg (by norm_num) (log_nonneg hx)

/-- Multiplier for a pair of consecutive gates. -/
def pairRatio (θ : ℝ) : ℝ := θ / (θ + 2 * (κ:ℝ))

theorem pairRatio_pos {θ : ℝ} (hθ : 0 < θ) : 0 < pairRatio θ := by
  have := kappa_pos
  unfold pairRatio
  positivity

theorem pairRatio_le {θ : ℝ} (hθ : 0 < θ) : pairRatio θ ≤ 1 := by
  have := kappa_pos
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem pairRatio_mono {θ φ : ℝ} (hθ : 0 < θ) (h : θ ≤ φ) :
    pairRatio θ ≤ pairRatio φ := by
  have hk := kappa_pos
  have hφ := hθ.trans_le h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right h hk.le]

def shiftCost (x : ℝ) := 2 * (κ:ℝ) * shift x / (867/1000)^2

theorem shiftCost_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ shiftCost x := by
  have hs := shift_nonneg hx
  have hk := kappa_pos
  unfold shiftCost
  positivity

/-- Relative change of the multiplier, controlling its power in each phase. -/
theorem pairRatio_shift {θ x : ℝ} (hθ : 867/1000 ≤ θ) (hx : 1 ≤ x) :
    pairRatio (θ + shift x) ≤ pairRatio θ * exp (shiftCost x) := by
  have hk := kappa_pos
  have hs := shift_nonneg hx
  have ht : 0 < θ := by linarith
  have hden : (867/1000:ℝ)^2 ≤ θ * (θ + shift x + 2 * (κ:ℝ)) := by
    rw [sq]
    exact mul_le_mul hθ (by linarith) (by norm_num) ht.le
  have hcost : 2 * (κ:ℝ) * shift x / (θ * (θ + shift x + 2 * (κ:ℝ))) ≤ shiftCost x :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  calc
    _ = pairRatio θ * (2 * (κ:ℝ) * shift x / (θ * (θ + shift x + 2 * (κ:ℝ))) + 1) := by
      unfold pairRatio
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((add_le_add_right hcost 1).trans (add_one_le_exp _)) (pairRatio_pos ht).le


/-- The affine bound after n pairs in one phase. -/
def shiftedPhase (x : ℝ) (θ : ℚ) (n : ℕ) (y : ℝ) : ℝ :=
  pressure θ + (y - pressure θ) * pairRatio ((θ:ℝ) + shift x)^n

theorem shiftedPhase_zero (x : ℝ) (θ : ℚ) (y : ℝ) : shiftedPhase x θ 0 y = y := by
  simp [shiftedPhase]

theorem shiftedPhase_succ (x : ℝ) (θ : ℚ) (n : ℕ) (y : ℝ) :
    shiftedPhase x θ (n+1) y =
    (pressure θ:ℝ) + (shiftedPhase x θ n y - pressure θ) *
      pairRatio ((θ:ℝ) + shift x) := by
  simp [shiftedPhase, pow_succ, mul_assoc]

theorem shiftedPhase_ge {x y : ℝ} {θ : ℚ} (n : ℕ) (hx : 1 ≤ x)
    (hθ : 0 < (θ:ℝ)) (hy : (pressure θ:ℝ) ≤ y) :
    (pressure θ:ℝ) ≤ shiftedPhase x θ n y := by
  have h : 0 < (θ:ℝ) + shift x := add_pos_of_pos_of_nonneg hθ (shift_nonneg hx)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hy)
    (pow_nonneg (pairRatio_pos h).le n))

private theorem affine_scale {Q Y y a b T E : ℝ} (hQ : 0 ≤ Q) (hY : 0 ≤ Y)
    (hy : y ≤ T * Y) (hT : 1 ≤ T) (hE : 1 ≤ E)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbe : b ≤ a * E) (hb : b ≤ 1) :
    Q + (y - Q) * b ≤ T * E * (Q + (Y - Q) * a) := by
  have hT' : 0 ≤ T := by linarith
  have ht := one_le_mul_of_one_le_of_one_le hT hE
  have h₁ := mul_le_mul_of_nonneg_right hy (ha.trans hab)
  have h₂ := mul_le_mul_of_nonneg_left hbe (mul_nonneg hT' hY)
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub_left hab (1:ℝ)) hQ
  have h₄ := le_mul_of_one_le_left (mul_nonneg hQ (sub_nonneg.mpr (hab.trans hb))) ht
  linarith only [h₁, h₂, h₃, h₄]

/-- Simultaneous comparison to the exact rational run of the pair recursion. -/
structure ScheduledBound (x : ℝ) (n : ℕ) (Y : ℚ) (y : ℝ) : Prop where
  nonneg : 0 ≤ (Y:ℝ)
  bound : y ≤ exp (4 * log x + n * shiftCost x) * Y

theorem ScheduledBound.step {x : ℝ} {n : ℕ} {Y : ℚ} {y : ℝ}
    (h : ScheduledBound x n Y y) (hx : 1 ≤ x) {θ : ℚ} (hθ : 867/1000 ≤ (θ:ℝ))
    (m : ℕ) :
    ScheduledBound x (n+m) (phase θ m Y) (shiftedPhase x θ m y) := by
  have hp := (pressure_pos θ).le
  have ht : 0 < (θ:ℝ) := by linarith
  have hs := shift_nonneg hx
  have hts := add_pos_of_pos_of_nonneg ht hs
  have H : (phase θ m Y:ℝ) = pressure θ + ((Y:ℝ) - pressure θ) * pairRatio θ ^ m := by
    unfold phase pairRatio
    push_cast
    rfl
  constructor
  · rw [H]
    have hA := mul_nonneg h.nonneg (pow_nonneg (pairRatio_pos ht).le m)
    have hB := mul_nonneg hp (sub_nonneg.mpr
      (pow_le_one₀ (pairRatio_pos ht).le (pairRatio_le ht) (n := m)))
    linarith only [hA, hB]
  · rw [H, Nat.cast_add, add_mul, ← add_assoc, exp_add (_ + _)]
    have hcost := shiftCost_nonneg hx
    have hlog := log_nonneg hx
    refine affine_scale hp h.nonneg h.bound (one_le_exp_iff.mpr (by positivity))
      (one_le_exp_iff.mpr (by positivity)) (pow_nonneg (pairRatio_pos ht).le _)
      (pow_le_pow_left₀ (pairRatio_pos ht).le (pairRatio_mono ht (by linarith)) _) ?_
      (pow_le_one₀ (pairRatio_pos hts).le (pairRatio_le hts))
    rw [exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (pairRatio_pos hts).le (pairRatio_shift hθ hx) _


def startCost (x : ℝ) := 361/1000 * (487872000:ℝ)^2 * x^4

def shiftedBase (x : ℝ) (τ : ℕ) : ℝ :=
  let n := (τ-2)/2
  let y := startCost x
  let y := shiftedPhase x (867/1000) (min n 64) y
  let y := shiftedPhase x (954/1000) (min (n-64) 38) y
  let y := shiftedPhase x (1040/1000) (min (n-102) 34) y
  let y := shiftedPhase x (1127/1000) (min (n-136) 36) y
  let y := shiftedPhase x (1214/1000) (min (n-172) 44) y
  shiftedPhase x (1300/1000) (min (n-216) 26) y

theorem schedule_length {n : ℕ} (hn : n ≤ 242) :
    0 + min n 64 + min (n-64) 38 + min (n-102) 34 +
      min (n-136) 36 + min (n-172) 44 + min (n-216) 26 = n := by
  omega

theorem schedule_nonneg {x : ℝ} {τ : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ) :
    ScheduledBound x ((τ-2)/2) (baseline τ) (shiftedBase x τ) := by
  have h₀ : ScheduledBound x 0 (361/1000 * 487872000^2) (startCost x) := by
    constructor
    · norm_num
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [show (4:ℝ) = (4:ℕ) by norm_num, exp_nat_mul, exp_log (by linarith : 0 < x)]
      unfold startCost
      push_cast
      exact le_of_eq (by ring)
  let n := (τ-2)/2
  have hn : n ≤ 242 := by have := hτ.range; unfold n; omega
  have h₁ := h₀.step hx (θ := 867/1000) (by norm_num) (min n 64)
  have h₂ := h₁.step hx (θ := 954/1000) (by norm_num) (min (n-64) 38)
  have h₃ := h₂.step hx (θ := 1040/1000) (by norm_num) (min (n-102) 34)
  have h₄ := h₃.step hx (θ := 1127/1000) (by norm_num) (min (n-136) 36)
  have h₅ := h₄.step hx (θ := 1214/1000) (by norm_num) (min (n-172) 44)
  have h₆ := h₅.step hx (θ := 1300/1000) (by norm_num) (min (n-216) 26)
  rw [schedule_length hn] at h₆
  exact h₆

def a₁ (τ : ℕ) : ℝ := 4 + 1/5 * τ * (κ:ℝ) / (867/1000)^2
def a₂ (τ : ℕ) : ℝ := τ * (κ:ℝ) / ((lastTheta τ:ℝ) + 2 * (κ:ℝ) + 1/5)

theorem shiftedBase_bound {x : ℝ} {τ : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ) :
    shiftedBase x τ ≤ exp (a₁ τ * log x) * (baseline τ:ℝ) := by
  have h := schedule_nonneg hx hτ
  apply h.bound.trans
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  apply exp_le_exp.mpr
  have hn : 2 * (((τ-2)/2 : ℕ) : ℝ) ≤ τ := by
    exact_mod_cast (show 2*((τ-2)/2) ≤ τ by omega)
  have hs := mul_le_mul_of_nonneg_right hn (shiftCost_nonneg hx)
  calc
    _ ≤ 4 * log x + τ * shiftCost x / 2 := by linarith only [hs]
    _ = _ := by unfold a₁ shiftCost shift; ring

theorem log_squared {x : ℝ} (hx : 1 ≤ x) : (log x)^2 ≤ x-1 := by
  have hl := log_nonneg hx
  have he := sum_le_exp_of_nonneg hl 4
  rw [exp_log (by linarith : 0 < x)] at he
  norm_num [sum_range_succ, Nat.factorial] at he
  have hq := mul_nonneg hl (sq_nonneg (log x - 3/2))
  linarith only [hl, he, hq]


private theorem ratio_discount {θ : ℝ} (hθ : 0 < θ) :
    pairRatio θ ≤ exp (-(2 * (κ:ℝ) / (θ + 2 * (κ:ℝ)))) := by
  have hk := kappa_pos
  apply le_trans _ (add_one_le_exp _)
  apply le_of_eq
  unfold pairRatio
  field_simp

/-- The additional complete pairs at the last temperature remove growth in x. -/
theorem extra_discount {x : ℝ} (hx : 1 ≤ x) (τ m : ℕ)
    (hm : (τ:ℝ) * (x-1) ≤ 2 * (m:ℝ)) :
    pairRatio ((lastTheta τ:ℝ) + shift x)^m ≤ exp (-(a₂ τ * log x)) := by
  let t := (lastTheta τ:ℝ)
  let k := (κ:ℝ)
  have ht : 0 < t := by unfold t; linarith [(last_theta_range τ).1]
  have hk : 0 < k := kappa_pos
  have hs := shift_nonneg hx
  have hts := add_pos_of_pos_of_nonneg ht hs
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith : 0 < x))
    (show 0 ≤ t + 2 * k by positivity)
  have h₂ := log_squared hx
  have h₃ : log x * (t + shift x + 2 * k) ≤ (x-1) * (t + 2*k + 1/5) := by
    unfold shift
    linarith only [h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (τ:ℝ) * k by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hm (show 0 ≤ k * (t + 2*k + 1/5) by positivity)
  apply (pow_le_pow_left₀ (pairRatio_pos hts).le (ratio_discount hts) m).trans
  rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
  change τ * k / (t + 2*k + 1/5) * log x ≤ m * (2 * k / (t + shift x + 2 * k))
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [h₄, h₅]

/-- Convexity at 0.9 gives the required monotonicity with no derivatives. -/
private theorem envelope {A B Q Y y r : ℝ}
    (ha : A ≤ 9/10 * B) (hb : 0 ≤ B) (hq : 0 ≤ Q) (hqy : 10*Q ≤ Y)
    (hy : y ≤ exp A * Y) (hr₀ : 0 ≤ r) (hr : r ≤ exp (-B)) :
    Q + (y-Q) * r ≤ Y := by
  have hY : 0 ≤ Y := by linarith
  have hconv := convexOn_exp.2 (Set.mem_univ B) (Set.mem_univ 0)
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hconv
  have hexp := (exp_le_exp.mpr ha).trans hconv
  have hmul := mul_le_mul_of_nonneg_right hexp hY
  have hdy := mul_nonneg (sub_nonneg.mpr hqy) (sub_nonneg.mpr (one_le_exp_iff.mpr hb))
  have haux : y - Q ≤ exp B * (Y-Q) := by linarith only [hy, hmul, hdy]
  have hstep := mul_le_mul_of_nonneg_right haux hr₀
  have hcap := mul_le_mul_of_nonneg_left hr (mul_nonneg (exp_pos B).le
    (show 0 ≤ Y-Q by linarith))
  rw [mul_right_comm _ _ (exp (-B)), ← exp_add, add_neg_cancel, exp_zero, one_mul] at hcap
  linarith only [hstep, hcap]

/-- Uniform all-depth form of the original six-phase bound, with an arbitrary
number of extra pairs large enough to meet the depth scaling. -/
theorem shifted_schedule_bound {x : ℝ} {τ : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ)
    (m : ℕ) (hm : (τ:ℝ) * (x-1) ≤ 2 * (m:ℝ)) :
    shiftedPhase x (lastTheta τ) m (shiftedBase x τ) ≤ baseline τ := by
  have hp : a₁ τ < 9/10 * a₂ τ := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hτ.power
    push_cast at h
    exact h
  have hq : 10 * (pressure (lastTheta τ):ℝ) < baseline τ := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hτ.pressure_small
    push_cast at h
    exact h
  have ht : 0 < (lastTheta τ:ℝ) := by linarith [(last_theta_range τ).1]
  have hk := kappa_pos
  have hlog := log_nonneg hx
  have ha : a₁ τ * log x ≤ 9/10 * (a₂ τ * log x) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.le hlog
  apply envelope ha (by unfold a₂; positivity) (pressure_pos _).le hq.le
    (shiftedBase_bound hx hτ) _ (extra_discount hx τ m hm)
  exact pow_nonneg (pairRatio_pos (add_pos_of_pos_of_nonneg ht (shift_nonneg hx))).le m

end
end Paper.DepthProof
