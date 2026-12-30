import Paper.CycleCircuitDeterminant

/-!
# Both conditional moments of a reveal (SM S3)

At a fixed record the prediction on revealing a bit has two values.
Interpolation gives the affine function on the two spins. All averages
below use the original finite probability table, including records
with a deterministic next bit.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Sampler Paper.CycleCircuit.Reveal
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}
  {F : Finset V} {x : V → Bool}

/-- Average on a fixed record, with Lean's total division. -/
def given (p : (V → Bool) → ℝ) (F : Finset V) (x : V → Bool)
    (f : (V → Bool) → ℝ) : ℝ :=
  (∑ y ∈ univ.filter (agreeOn F x), p y * f y) / marginalOn p F x

theorem given_congr {f g : (V → Bool) → ℝ} (h : ∀ y, agreeOn F x y → f y = g y) :
    given p F x f = given p F x g := by
  unfold given
  exact congrArg (· / marginalOn p F x)
    (sum_congr rfl fun y hy => by rw [h y (mem_filter.mp hy).2])

theorem given_mul (p : (V → Bool) → ℝ) (F : Finset V) (x : V → Bool)
    (a : ℝ) (f : (V → Bool) → ℝ) :
    given p F x (fun y => a * f y) = a * given p F x f := by
  unfold given
  rw [← mul_div_assoc,mul_sum]
  exact congrArg (· / marginalOn p F x)
    (sum_congr rfl fun y _ => mul_left_comm _ _ _)

theorem given_sub (p : (V → Bool) → ℝ) (F : Finset V) (x : V → Bool)
    (f g : (V → Bool) → ℝ) :
    given p F x (fun y => f y - g y) = given p F x f - given p F x g := by
  simp only [given,mul_sub,sum_sub_distrib,sub_div]

theorem given_bit (hm : marginalOn p F x ≠ 0) (j : V) (f : Bool → ℝ) :
    let b := condSpinOn p F j x
    given p F x (fun y => f (y j)) =
      (1+b)/2 * f false + (1-b)/2 * f true := by
  intro b
  unfold given b
  rw [sum_joint p F j j x (fun _ b => f b), spin_column p F j j x,
      ← total_joint p F j j x]
  rw [← total_joint p F j j x] at hm
  unfold total mass at hm ⊢
  field_simp [hm]
  ring

theorem given_affine (hm : marginalOn p F x ≠ 0) (j : V) (a₀ a₁ : ℝ) :
    given p F x (fun y => a₀ + a₁ * signBit (y j)) =
      a₀ + a₁ * condSpinOn p F j x := by
  rw [given_bit hm j (fun t => a₀ + a₁ * signBit t)]
  norm_num [signBit]
  ring

theorem given_variance (hm : marginalOn p F x ≠ 0) (j : V) :
    given p F x (fun y => (signBit (y j) - condSpinOn p F j x)^2) =
      1 - (condSpinOn p F j x)^2 := by
  rw [given_bit hm j (fun t => (signBit t - condSpinOn p F j x)^2)]
  norm_num [signBit]
  ring

theorem given_abs (hp : ∀ y, 0 ≤ p y) (hm : marginalOn p F x ≠ 0) (j : V) :
    given p F x (fun y => |signBit (y j) - condSpinOn p F j x|) =
      1 - (condSpinOn p F j x)^2 := by
  obtain ⟨hl,hu⟩ := condFalseOn_bounds hp F j x
  have hp₁ : 0 ≤ 1 - condSpinOn p F j x := by unfold condSpinOn; linarith
  have hn₁ : -1 - condSpinOn p F j x ≤ 0 := by unfold condSpinOn; linarith
  rw [given_bit hm j (fun t => |signBit t - condSpinOn p F j x|)]
  simp only [signBit,ite_true,Bool.false_eq_true,if_false,abs_of_nonneg hp₁,
    abs_of_nonpos hn₁]
  ring

def intercept (J : Table) := (columnMean J false + columnMean J true) / 2

def gradient (J : Table) := (columnMean J false - columnMean J true) / 2

theorem interpolate (J : Table) (t : Bool) :
    columnMean J t = intercept J + gradient J * signBit t := by
  cases t <;> norm_num [intercept,gradient,signBit] <;> ring

theorem affine_prediction (p : (V → Bool) → ℝ) (i j : V) {y : V → Bool}
    (h : agreeOn F x y) :
    condSpinOn p (insert j F) i y = intercept (joint p F i j x) +
      gradient (joint p F i j x) * signBit (y j) := by
  rw [spin_insert, ← joint_congr p i j h]
  exact interpolate _ _

/-- Condition one more time on the revealed bit inside an expectation.
The multiplier may be any function of that bit. -/
theorem condition_again (hp : ∀ y, 0 ≤ p y) (F : Finset V) (x : V → Bool)
    (i j : V) (a : ℝ) (f : Bool → ℝ) :
    given p F x (fun y => (signBit (y i) - a) * f (y j)) =
      given p F x (fun y => (condSpinOn p (insert j F) i y - a) * f (y j)) := by
  let J := joint p F i j x
  refine Eq.trans ?_ (given_congr (p := p) (F := F) (x := x)
    (f := fun y => (columnMean J (y j) - a) * f (y j)) (fun y h => ?_))
  · unfold given
    rw [sum_joint p F i j x (fun s t => (signBit s - a) * f t),
        sum_joint p F i j x (fun _ t => (columnMean J t - a) * f t)]
    apply congrArg (· / marginalOn p F x)
    have h₀ := columnMass_mul_mean (joint_nonneg hp F i j x) false
    have h₁ := columnMass_mul_mean (joint_nonneg hp F i j x) true
    unfold columnMass at h₀ h₁
    norm_num only [J,signBit,Bool.false_eq_true,ite_true,if_false]
    linear_combination -f false * h₀ - f true * h₁
  · rw [spin_insert,← joint_congr p i j h]
    rfl

theorem affine_mean (hp : ∀ y, 0 ≤ p y) (hm : marginalOn p F x ≠ 0) (i j : V) :
    condSpinOn p F i x = intercept (joint p F i j x) +
      gradient (joint p F i j x) * condSpinOn p F j x := by
  have h := condition_again hp F x i j 0 (fun _ => 1)
  simp only [sub_zero,mul_one] at h
  have ha := given_affine hm i 0 1
  simp only [zero_add,one_mul] at ha
  rw [← ha,h,← given_affine hm]
  exact given_congr fun _ h => affine_prediction p i j h

theorem centered_covariance (hm : marginalOn p F x ≠ 0) (i j : V) :
    condCovOn p F i j x = given p F x (fun y =>
      (signBit (y i) - condSpinOn p F i x) * (signBit (y j) - condSpinOn p F j x)) := by
  have hz := given_affine hm i (-condSpinOn p F i x) 1
  simp only [one_mul,neg_add_cancel] at hz
  simp only [mul_sub]
  rw [given_sub]
  have hz' : given p F x (fun y => (signBit (y i) - condSpinOn p F i x) *
      condSpinOn p F j x) = 0 := by
    simp_rw [mul_comm _ (condSpinOn p F j x),sub_eq_add_neg,add_comm _ (-condSpinOn p F i x)]
    rw [given_mul,hz,mul_zero]
  rw [hz',sub_zero]
  simp only [condCovOn,hm,if_false,given]

/-- The three identities in the covariance computation, including
conditioning on the second spin and the centered second moment. -/
theorem affine_covariance (hp : ∀ y, 0 ≤ p y) (hm : marginalOn p F x ≠ 0) (i j : V) :
    condCovOn p F i j x = gradient (joint p F i j x) * (1 - (condSpinOn p F j x)^2) := by
  let a₁ := gradient (joint p F i j x)
  let b := condSpinOn p F j x
  calc
    _ = given p F x (fun y => (signBit (y i) - condSpinOn p F i x) *
        (signBit (y j) - b)) := centered_covariance hm i j
    _ = given p F x (fun y => (condSpinOn p (insert j F) i y - condSpinOn p F i x) *
        (signBit (y j) - b)) := condition_again hp F x i j _ (fun t => signBit t - b)
    _ = given p F x (fun y => a₁ * (signBit (y j) - b)^2) := by
      refine given_congr fun y hy => ?_
      rw [affine_prediction p i j hy, affine_mean hp hm i j]
      unfold a₁ b
      ring
    _ = a₁ * given p F x (fun y => (signBit (y j) - b)^2) := given_mul _ _ _ _ _
    _ = _ := by unfold b; rw [given_variance hm]

theorem affine_increment (hp : ∀ y, 0 ≤ p y) (hm : marginalOn p F x ≠ 0) (i j : V) :
    given p F x (fun y => |condSpinOn p (insert j F) i y - condSpinOn p F i x|) =
      |condCovOn p F i j x| := by
  let b := condSpinOn p F j x
  have hv : 0 ≤ 1 - b^2 := by
    unfold b
    rw [← given_abs hp hm]
    exact div_nonneg (sum_nonneg fun y _ => mul_nonneg (hp y) (abs_nonneg _))
      (marginalOn_nonneg hp _ _)
  rw [affine_covariance hp hm i j,abs_mul,abs_of_nonneg hv,← given_abs hp hm j,
    ← given_mul]
  refine given_congr fun y hy => ?_
  rw [affine_prediction p i j hy,affine_mean hp hm i j,← abs_mul]
  exact congrArg abs (by ring)

end
end Paper.ReviewBandchain
