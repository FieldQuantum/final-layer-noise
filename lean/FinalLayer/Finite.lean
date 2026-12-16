import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional spin identities and finite total variation. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def tv (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

def push (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x * K x y

def Stochastic (K : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

theorem tv_triangle (p q r : X → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x)

theorem tv_push (p q : X → ℝ) {K : X → Y → ℝ} (hK : Stochastic K) :
    tv (push p K) (push q K) ≤ tv p q := by
  unfold tv push
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |p x - q x| * K x y := by
      apply sum_le_sum
      intro y _
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro x _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hK.1 x y)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, hK.2, mul_one]

theorem tv_mix {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (K L : X → Y → ℝ) :
    tv (push p K) (push p L) ≤ ∑ x, p x * tv (K x) (L x) := by
  unfold tv push
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset X))]
  apply sum_le_sum
  intro y _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hp x)]

theorem tv_step {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (q : X → ℝ)
    (K : X → Y → ℝ) {L : X → Y → ℝ} (hL : Stochastic L) :
    tv (push p K) (push q L) ≤ tv p q + ∑ x, p x * tv (K x) (L x) := by
  rw [add_comm]
  exact (tv_triangle _ (push p L) _).trans (add_le_add (tv_mix hp K L) (tv_push p q hL))

theorem tv_hybrid (P : ℕ → X → ℝ) (e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, tv (P i) (P (i+1)) ≤ e i / 2) :
    tv (P 0) (P n) ≤ (∑ i ∈ range n, e i) / 2 := by
  induction n with
  | zero => simp [tv]
  | succ n ih =>
    rw [sum_range_succ, add_div]
    exact (tv_triangle _ (P n) _).trans (add_le_add
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n)))

theorem tv_fill (p q : X → ℝ) {f : Y → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hn : ∑ y, f y = 1) :
    tv (fun z : X × Y => p z.1 * f z.2) (fun z => q z.1 * f z.2) = tv p q := by
  unfold tv
  rw [Fintype.sum_prod_type]
  simp_rw [← sub_mul, abs_mul, fun y => abs_of_nonneg (hf y), ← mul_sum, hn, mul_one]

def bit (p : ℝ) (b : Bool) : ℝ := if b then 1-p else p

theorem tv_bit (p q : ℝ) : tv (bit p) (bit q) = |(2*p-1) - (2*q-1)| / 2 := by
  simp only [tv, Fintype.sum_bool, bit, Bool.false_eq_true, ite_false, ite_true]
  rw [show 1-p-(1-q) = -(p-q) by ring, abs_neg,
    show 2*p-1-(2*q-1) = 2*(p-q) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

def mass (a b c d : ℝ) : ℝ := a + b + c + d
def det4 (a b c d : ℝ) : ℝ := a*d - b*c

theorem spin_covariance (a b c d : ℝ) (h : mass a b c d ≠ 0) :
    (a-b-c+d) / mass a b c d -
      ((a+b-c-d) / mass a b c d) * ((a-b+c-d) / mass a b c d) =
      4 * det4 a b c d / (mass a b c d)^2 := by
  field_simp
  unfold mass det4
  ring

theorem reveal (a b c d : ℝ) (h : mass a b c d = 1) :
    |(a-c) - (a+c)*(a+b-c-d)| + |(b-d) - (b+d)*(a+b-c-d)| =
    |4 * det4 a b c d| := by
  unfold mass at h
  have ha : a = 1-b-c-d := by linarith
  have h₁ : a-c - (a+c)*(a+b-c-d) = 2 * det4 a b c d := by
    rw [ha]; unfold det4; ring
  have h₂ : b-d - (b+d)*(a+b-c-d) = -(2 * det4 a b c d) := by
    rw [ha]; unfold det4; ring
  rw [h₁, h₂, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem det_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4 * |det4 a b c d| ≤ (mass a b c d)^2 := by
  have h₁ : (a+d)^2 ≤ (mass a b c d)^2 :=
    pow_le_pow_left₀ (by positivity) (by unfold mass; linarith) 2
  have h₂ : (b+c)^2 ≤ (mass a b c d)^2 :=
    pow_le_pow_left₀ (by positivity) (by unfold mass; linarith) 2
  unfold det4
  rcases le_total 0 (a*d-b*c) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (a-d), mul_nonneg hb hc]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (b-c), mul_nonneg ha hd]

theorem remove_denominator {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4 * |det4 a b c d| / mass a b c d ≤ Real.sqrt |16 * det4 a b c d| / 2 := by
  have hm : 0 ≤ mass a b c d := by unfold mass; positivity
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero]; positivity
  have hbnd := det_le ha hb hc hd
  have hs := Real.sq_sqrt (abs_nonneg (det4 a b c d))
  have hn := Real.sqrt_nonneg |det4 a b c d|
  have hu : 2 * Real.sqrt |det4 a b c d| ≤ mass a b c d := by nlinarith
  have he : Real.sqrt |16 * det4 a b c d| = 4 * Real.sqrt |det4 a b c d| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16), Real.sqrt_mul (by norm_num)]
    rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [he, div_le_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_left hu hn]

end
end FinalLayer
