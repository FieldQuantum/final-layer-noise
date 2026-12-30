import Paper.RouteEstimatesGuards
import Paper.RouteEstimatesLast

/-!
# SM S10. Last-row error from the two final denominator rules

The bounds are uniform over all choices of retained sites and exact
probability laws. They concern the mean over an ideal record. They do
not bound errors in generating the record or evaluating circuit tensors.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.Sampler Paper.ObservableMean
noncomputable section

variable {r c : ℕ} {P : Law r c} {η : ℝ}

abbrev Predictor (r c : ℕ) :=
  Law r c → Finset (Cell r c) → Cell r c → (Cell r c → Bool) → ℝ

def test (g : Predictor r c) (P : Law r c) (S : Finset (Cell r c)) (w : ℕ)
    (i : Cell r c) (x : Cell r c → Bool) :=
  if i ∈ retained S then |g P (before S i) i x - g P (recent S w i) i x| else 0

def guardedRow (g : Predictor r c) (P : Law r c) (S : Finset (Cell r c)) (w : ℕ)
    (x : Cell r c → Bool) :=
  (∑ i ∈ bottom r c, test g P S w i x) / c

private theorem discrepancy (a b u v : ℝ) :
    abs (|a - b| - |u - v|) ≤ |a - u| + |b - v| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show a-b-(u-v) = (a-u) - (b-v) by ring]
  exact abs_sub _ _

theorem site_error (hp : ∀ x, 0 ≤ P x) (hη : 0 ≤ η) {g : Predictor r c}
    (hg : ∀ H i, mean P (fun x => |g P H i x - condBitOn P H i x true|) ≤ η)
    (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    |mean P (test g P S w i) - delta P S w i| ≤ 2*η := by
  rw [ideal_record]
  by_cases hi : i ∈ retained S
  · unfold mean
    rw [← sum_sub_distrib,two_mul]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add
      (hg (before S i) i) (hg (recent S w i) i)))
    unfold mean
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub,← mul_add,abs_mul,abs_of_nonneg (hp x),test,if_pos hi,
      changeAt,if_pos hi,history]
    exact mul_le_mul_of_nonneg_left (discrepancy _ _ _ _) (hp x)
  · simp [mean,test,changeAt,hi,hη]

theorem row_error (hr : 0 < r) (hc : 0 < c) (hp : ∀ x, 0 ≤ P x) (hη : 0 ≤ η)
    {g : Predictor r c}
    (hg : ∀ H i, mean P (fun x => |g P H i x - condBitOn P H i x true|) ≤ η)
    (S : Finset (Cell r c)) (w : ℕ) :
    |mean P (guardedRow g P S w) - rowMean P S w| ≤ 2*η := by
  unfold guardedRow rowMean
  rw [mean_of_sum P (fun x i => test g P S w i x),← sub_div,
    abs_div,abs_of_pos (by positivity : (0:ℝ) < c),← sum_sub_distrib,
    div_le_iff₀ (by positivity : (0:ℝ) < c)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ bottom r c, 2*η := sum_le_sum fun i _ => site_error hp hη hg S w i
    _ = _ := by rw [sum_const,bottom_card hr,nsmul_eq_mul,mul_comm]

/-- The direct contraction computes joint masses and uses a floor of
ten to the minus three hundred. This includes both narrow strips. -/
theorem depth_eight (hr : 0 < r) (hc : 0 < c) (hn : r*c ≤ 64)
    (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (S : Finset (Cell r c)) (w : ℕ) :
    |mean P (guardedRow (absoluteFloor (1/10^300)) P S w) - rowMean P S w| <
      1/10^280 := by
  apply lt_of_le_of_lt (b := 2*((2:ℝ)^64 * (1/10^300))) _ (by norm_num)
  refine row_error hr hc hp (by positivity) (fun H i => ?_) S w
  have hh : H.card ≤ 64 := (card_le_univ H).trans (by simpa [Cell] using hn)
  exact (absolute_error hp sp (by positivity) H i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh) (by positivity))

/-- The row-transfer readout first conditions on previous rows and
then tests the mass of the retained part of the current row prefix. -/
theorem depth_six (hr : 0 < r) (hc : 0 < c) (hn : c ≤ 10)
    (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (S : Finset (Cell r c)) (w : ℕ) :
    |mean P (guardedRow (relativeFloor (1/10^30)) P S w) - rowMean P S w| ≤
      2048/10^30 := by
  apply le_trans (b := 2*((2:ℝ)^c * (1/10^30)))
  · exact row_error hr hc hp (by positivity) (relative_error hp sp (by positivity)) S w
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    norm_num at h ⊢
    linarith

end
end Paper.RouteEstimates.Rectangle
