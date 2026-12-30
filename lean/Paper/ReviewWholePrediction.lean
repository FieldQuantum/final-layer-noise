import Paper.ReviewWholePredictionArrays
import Paper.EmpiricalTV

/-!
# S9. Law and matched-mask ratio of the last-row prediction shortcut

The first draw is from the full word law P. The second draw is a full
last-block word, conditional on only the retained middle block. Keeping
its observed coordinates gives exactly the truncated proposal. If an
exterior block was erased, the code instead keeps the original draw.

The likelihood identity is proved in multiplicative form on every word,
and in quotient form on the proposal support. We make no strict positivity
assumptions on P. The fallback at an impossible middle string never runs
with positive probability.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Prediction

open Finset FinalLayer Paper.ObservableMean
open scoped Classical
noncomputable section

variable {Ω A B J C : Type} [Fintype Ω] [Fintype J]
  (V : View Ω A B J C) (P : Ω → ℝ)

/-- A conditional draw on the full last block. At an impossible middle
string the fallback keeps the last block of the input word. -/
def redraw (x : Ω) (j : J) :=
  if 0 < mass V P (V.middle x) then t V P (V.middle x) j / mass V P (V.middle x)
  else if V.last x = j then 1 else 0

/-- Replace the last block, then read the retained positions. -/
def refresh (z : B × C × A) :=
  ∑ x, P x * ∑ j, if (V.middle x, V.keep j, V.first x) = z then redraw V P x j else 0

/-- The shortcut taken in `predict_last`, including the bypass branch. -/
def driver (z : B × C × A) := if erased V then exact V P z else refresh V P z

/-- First and middle marginal times the conditional probability of the
retained last assignment given just the retained middle. -/
def block (z : B × C × A) :=
  pre V P z.1 z.2.2 * (tail V P z.1 z.2.1 / if 0 < mass V P z.1 then mass V P z.1 else 1)

/-- The two quotients evaluated by the driver. The target can be zero
even when both denominators are strictly positive. -/
def ratio (z : B × C × A) :=
  if erased V then 1 else
    (joint V P z.1 z.2.1 z.2.2 / pre V P z.1 z.2.2) *
    (mass V P z.1 / tail V P z.1 z.2.1)

theorem block_cell [Fintype A] [Fintype C] (z : B × C × A) :
    block V P z = Split.cell (fun c a => exact V P (z.1,c,a)) z.2.1 z.2.2 := by
  rw [block,pre_col,tail_row,mass_table]
  rfl

/-- If either exterior observation is constant the cross product
factorizes even at impossible output words. -/
theorem erased_cross (he : erased V) (b : B) (c : C) (a : A) :
    pre V P b a * tail V P b c = exact V P (b,c,a) * mass V P b := by
  rw [pre_eq,tail_eq,mass_eq,exact]
  rcases he with h | h
  · by_cases ha : ∃ x, V.first x = a
    · obtain ⟨x,rfl⟩ := ha
      simp [read,h _ x,mul_comm]
    · simp only [not_exists] at ha
      simp [read,ha]
  · by_cases hc : ∃ j, V.keep j = c
    · obtain ⟨j,rfl⟩ := hc
      simp [read,h _ j]
    · simp only [not_exists] at hc
      simp [read,hc]

variable {P} (hp : ∀ x, 0 ≤ P x)
include hp

theorem redraw_stochastic : Stochastic (redraw V P) := by
  constructor
  · intro x j
    unfold redraw
    split
    · next h => exact div_nonneg (t_nonneg V hp _ _) h.le
    · split <;> simp
  · intro x
    by_cases h : 0 < mass V P (V.middle x)
    · simp only [redraw,if_pos h,← sum_div]
      exact div_self h.ne'
    · simp [redraw,h]

/-- The checks on prefix and middle mass and on the retained tail in
`predict_last` cannot fail along a path of positive probability. -/
theorem path_support (x : Ω) (j : J) (hx : 0 < P x) (hj : 0 < redraw V P x j) :
    0 < pre V P (V.middle x) (V.first x) ∧ 0 < mass V P (V.middle x) ∧
    0 < tail V P (V.middle x) (V.keep j) := by
  obtain ⟨ha,hb⟩ := input_support V hp x hx
  rw [redraw,if_pos hb] at hj
  exact ⟨ha,hb,tail_support V hp _ _ (by simpa using (lt_div_iff₀ hb).mp hj)⟩

theorem refresh_eq_block (z : B × C × A) : refresh V P z = block V P z := by
  obtain ⟨b,c,a⟩ := z
  unfold refresh block
  dsimp only
  rw [pre_eq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  by_cases h : V.middle x = b ∧ V.first x = a
  · obtain ⟨rfl,rfl⟩ := h
    have hm := (input_support V hp x hx).2
    simp only [Prod.mk.injEq,true_and,and_true,if_true,redraw,if_pos hm,tail,sum_div]
    refine congrArg (P x * ·) (sum_congr rfl fun j _ => ?_)
    split <;> simp
  · rw [if_neg h,zero_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ => if_neg ?_)
    intro he
    exact h ⟨(Prod.mk.inj he).1,(Prod.mk.inj (Prod.mk.inj he).2).2⟩

theorem erased_block (he : erased V) (z : B × C × A) : block V P z = exact V P z := by
  obtain ⟨b,c,a⟩ := z
  unfold block
  dsimp only
  rw [← mul_div_assoc,erased_cross V P he]
  split
  · next h => exact mul_div_cancel_right₀ _ h.ne'
  · next h =>
      have h0 : exact V P (b,c,a) = 0 := le_antisymm
        ((exact_le_pre V hp b c a).trans ((pre_le_mass V hp b a).trans (le_of_not_gt h)))
        (exact_nonneg V hp _)
      simp [h0]

/-- The shortcut and the truncated block proposal agree pointwise. -/
theorem driver_eq_block : driver V P = block V P := by
  funext z
  unfold driver
  split
  · next h => exact (erased_block V hp h z).symm
  · exact refresh_eq_block V hp z

theorem driver_nonneg (z : B × C × A) : 0 ≤ driver V P z := by
  rw [driver_eq_block V hp,← refresh_eq_block V hp]
  refine sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun j _ => ?_)
  split
  · exact (redraw_stochastic V hp).1 _ _
  · exact le_rfl

theorem driver_sum [Fintype A] [Fintype B] [Fintype C] :
    ∑ z, driver V P z = ∑ x, P x := by
  simp_rw [driver_eq_block V hp,← refresh_eq_block V hp,refresh]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,sum_comm]
  simp [(redraw_stochastic V hp).2 x]

/-- All words, including outputs of zero proposal probability and middle
strings of zero mass. -/
theorem ratio_identity (z : B × C × A) :
    driver V P z * ratio V P z = exact V P z := by
  obtain ⟨b,c,a⟩ := z
  by_cases he : erased V
  · simp [driver,ratio,he]
  rw [driver_eq_block V hp,block,ratio,if_neg he]
  dsimp only
  rw [joint_eq]
  rcases (exact_nonneg V hp (b,c,a)).eq_or_lt with h | h
  · simp [← h]
  have ha := h.trans_le (exact_le_pre V hp b c a)
  have hc := h.trans_le (exact_le_tail V hp b c a)
  have hb := ha.trans_le (pre_le_mass V hp b a)
  rw [if_pos hb]
  field_simp
  ring

theorem matched_ratio (z : B × C × A) (hz : driver V P z ≠ 0) :
    ratio V P z = exact V P z / driver V P z := by
  rw [← ratio_identity V hp z,mul_div_cancel_left₀ _ hz]

/-- A common refill kernel may depend on the retained word. It only
needs to leave every retained coordinate unchanged. -/
theorem fill_identity [Fintype A] [Fintype B] [Fintype C] {Y : Type}
    (K : B × C × A → Y → ℝ) (obs : Y → B × C × A)
    (hk : ∀ z y, z ≠ obs y → K z y = 0) (y : Y) :
    push (driver V P) K y * ratio V P (obs y) = push (exact V P) K y := by
  rw [push,push,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z = obs y
  · rw [h,mul_right_comm,ratio_identity V hp]
  · simp [hk z y h]

theorem fill_ratio [Fintype A] [Fintype B] [Fintype C] {Y : Type}
    (K : B × C × A → Y → ℝ) (obs : Y → B × C × A)
    (hk : ∀ z y, z ≠ obs y → K z y = 0) (y : Y) (hy : push (driver V P) K y ≠ 0) :
    ratio V P (obs y) = push (exact V P) K y / push (driver V P) K y := by
  rw [← fill_identity V hp K obs hk,mul_div_cancel_left₀ _ hy]

theorem mean_shortfall [Fintype A] [Fintype B] [Fintype C] (hs : ∑ x, P x = 1) :
    mean (driver V P) (fun z => max 0 (1 - ratio V P z)) = tv (exact V P) (driver V P) := by
  rw [← likelihood_tv (exact_nonneg V hp) (driver_nonneg V hp)
    ((exact_sum V P).trans hs) ((driver_sum V hp).trans hs)]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : driver V P z = 0
  · simp [h]
  · simp only [shortfall,matched_ratio V hp z h]

end
end Paper.Empirical.Patch.Prediction
