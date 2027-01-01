import Paper.LabelWordsCore
import Paper.MainTheorems
import Paper.RouteBudgetMean

/-!
# A finite fair-coin mixture for the near-one accuracy regime

One program uses the first tape when the coin is true and the second
tape when it is false. Unused random bits are counted. The branch choice
requires no access to the target probability table or to the better error
bound. The bound holds if either branch has the desired mean improvement.
-/
set_option autoImplicit false
namespace Paper.NewBlend
open Finset MeasureTheory FinalLayer
open Paper.LabelWords (empirical empirical_nonneg empirical_sum empirical_equiv empirical_fst)
noncomputable section

variable {R S X Y : Type}

/-- The coin is independent of both branch tapes. -/
def choose (f : R → Y) (g : S → Y) (t : Bool × R × S) : Y :=
  if t.1 then f t.2.1 else g t.2.2

theorem tape_card [Fintype R] [Fintype S] {r s : ℕ}
    (hr : Fintype.card R = 2^r) (hs : Fintype.card S = 2^s) :
    Fintype.card (Bool × R × S) = 2^(1+r+s) := by
  simp [Fintype.card_prod,hr,hs,pow_add,mul_assoc]

theorem measurable_choose [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → R → Y} {g : X → S → Y}
    (hf : ∀ r, Measurable fun x => f x r) (hg : ∀ s, Measurable fun x => g x s)
    (t : Bool × R × S) : Measurable fun x => choose (f x) (g x) t := by
  rcases t with ⟨b,r,s⟩
  cases b
  · exact hg s
  · exact hf r

variable [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [DecidableEq Y]

omit [Nonempty R] in
private theorem coin_law (f g : R → Y) (y : Y) :
    empirical (fun t : Bool × R => if t.1 then f t.2 else g t.2) y =
      (empirical f y + empirical g y) / 2 := by
  unfold empirical
  simp_rw [← sum_boole]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  rw [← add_div, div_div, mul_comm (2:ℝ)]

/-- Exact law, even when the two tapes have different cardinalities. -/
theorem choose_law (f : R → Y) (g : S → Y) (y : Y) :
    empirical (choose f g) y = (empirical f y + empirical g y) / 2 := by
  have hg : empirical (fun t : R × S => g t.2) = empirical g :=
    (empirical_equiv (fun t : S × R => g t.1) (Equiv.prodComm R S)).trans (empirical_fst g)
  have h := coin_law (fun t : R × S => f t.1) (fun t => g t.2) y
  rw [empirical_fst f, hg] at h
  exact h

variable [Fintype Y]

theorem tv_choose (p : Y → ℝ) (f : R → Y) (g : S → Y) :
    tv p (empirical (choose f g)) ≤ (tv p (empirical f) + tv p (empirical g)) / 2 := by
  unfold tv
  have h (y : Y) : |p y - empirical (choose f g) y| ≤
      (|p y - empirical f y| + |p y - empirical g y|)/2 := by
    rw [choose_law, show p y - (empirical f y + empirical g y) / 2 =
      ((p y - empirical f y) + (p y - empirical g y)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Nonempty R] in
theorem measurable_empirical {f : X → R → Y} (hf : ∀ r, Measurable fun x => f x r)
    (y : Y) : Measurable fun x => empirical (f x) y := by
  simp_rw [empirical, ← sum_boole]
  exact (Finset.measurable_sum _ fun r _ =>
    (measurable_of_countable (fun z : Y => if z = y then (1:ℝ) else 0)).comp (hf r)).div
      measurable_const

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem mean_one (p : X → Y → ℝ) (f : X → R → Y)
    (hp : ∀ y, Measurable fun x => p x y)
    (hn : ∀ x y, 0 ≤ p x y) (hs : ∀ x, ∑ y, p x y = 1)
    (hf : ∀ r, Measurable fun x => f x r) :
    Integrable (fun x => tv (p x) (empirical (f x))) μ ∧
    (∫ x, tv (p x) (empirical (f x)) ∂μ) ≤ 1 := by
  have h (x : X) : tv (p x) (empirical (f x)) ≤ 1 :=
    MainTheorems.tv_le_one_of_prob (hn x) (hs x) (empirical_nonneg _) (empirical_sum _)
  have hm := RouteBudget.tv_measurable hp (measurable_empirical hf)
  have hi : Integrable (fun x => tv (p x) (empirical (f x))) μ := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (RouteBudget.tv_nonnegative _ _)]
    exact h x
  refine ⟨hi,(integral_mono hi (integrable_const (1:ℝ)) h).trans_eq ?_⟩
  simp

theorem mean_gap (p : X → Y → ℝ) (f : X → R → Y) (g : X → S → Y)
    (hp : ∀ y, Measurable fun x => p x y)
    (hn : ∀ x y, 0 ≤ p x y) (hs : ∀ x, ∑ y, p x y = 1)
    (hf : ∀ r, Measurable fun x => f x r) (hg : ∀ s, Measurable fun x => g x s)
    {δ : ℝ} (hb : (∫ x, tv (p x) (empirical (f x)) ∂μ) ≤ 1-δ ∨
      (∫ x, tv (p x) (empirical (g x)) ∂μ) ≤ 1-δ) :
    Integrable (fun x => tv (p x) (empirical (choose (f x) (g x)))) μ ∧
    (∫ x, tv (p x) (empirical (choose (f x) (g x))) ∂μ) ≤ 1-δ/2 := by
  obtain ⟨hi,hi'⟩ := mean_one μ p f hp hn hs hf
  obtain ⟨hj,hj'⟩ := mean_one μ p g hp hn hs hg
  have hk := (mean_one μ p (fun x => choose (f x) (g x)) hp hn hs
    (measurable_choose hf hg)).1
  refine ⟨hk, (integral_mono hk ((hi.add hj).div_const 2)
    (fun x => tv_choose (p x) (f x) (g x))).trans ?_⟩
  rw [integral_div, integral_add' hi hj]
  rcases hb with h | h <;> linarith

end
end Paper.NewBlend
