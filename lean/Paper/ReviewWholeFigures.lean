import Paper.ReviewWholeCases
import Paper.CycleCircuitExposedStop
import Mathlib.Data.Complex.ExponentialBounds

/-! # Numerical examples and the stopping average in SM S3 -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer
open Paper.CycleCircuit (blockGap)
open Paper.CycleCircuit.Exposed (tolerance First Pass ratio)
noncomputable section

/-- At step j the charge b j is paid by the change from k j to k (j+1). -/
theorem logarithmic_sum (n K : ℕ) (k b : ℕ → ℝ)
    (hp : ∀ j ≤ n, 1 ≤ k j) (hb : ∀ j < n, b j ≤ k (j+1) - k j)
    (he : k n ≤ 3 * (K:ℝ)^2) :
    (∑ j ∈ range n, b j / k (j+1)) ≤ ∑ j ∈ range n, (k (j+1) - k j) / k (j+1) ∧
    (∑ j ∈ range n, (k (j+1) - k j) / k (j+1)) ≤ ∑ j ∈ range n, log (k (j+1) / k j) ∧
    (∑ j ∈ range n, log (k (j+1) / k j)) = log (k n / k 0) ∧
    log (k n / k 0) ≤ log (3 * (K:ℝ)^2) := by
  have h (j : ℕ) (hj : j ≤ n) := zero_lt_one.trans_le (hp j hj)
  refine ⟨sum_le_sum ?_,sum_le_sum ?_,?_,?_⟩
  · intro j hj
    exact div_le_div_of_nonneg_right (hb j (mem_range.mp hj)) (h _ (mem_range.mp hj)).le
  · intro j hj
    have hn := mem_range.mp hj
    have h₁ := h j hn.le
    have h₂ := h (j+1) hn
    have hl := log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [log_div h₁.ne' h₂.ne'] at hl
    rw [sub_div,div_self h₂.ne',log_div h₂.ne' h₁.ne']
    linarith
  · rw [log_div (h n le_rfl).ne' (h 0 (Nat.zero_le _)).ne',
      ← sum_range_sub (fun j => log (k j))]
    exact sum_congr rfl fun j hj => log_div (h _ (mem_range.mp hj)).ne'
      (h _ (mem_range.mp hj).le).ne'
  · rw [log_div (h n le_rfl).ne' (h 0 (Nat.zero_le _)).ne']
    exact (sub_le_self _ (log_nonneg (hp _ (Nat.zero_le _)))).trans
      (log_le_log (h n le_rfl) he)

/-- The illustrated K gives a tolerance rounding to 0.212. -/
theorem figure_stop :
    512/8 = (64:ℕ) ∧ 0.2115 < tolerance 512 ∧ tolerance 512 < 0.2125 ∧
    1/9 < tolerance 512 ∧ tolerance 512 < 3/8 := by
  have hl := log_le_sub_one_of_pos (show 0 < exp 1 / 3 by positivity)
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hl
  have hu := log_le_sub_one_of_pos (show 0 < 3 * exp (-1) by positivity)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hu
  have ht : tolerance 512 = (log 3 + 18 * log 2) / 64 := by
    unfold tolerance
    rw [show 3*(↑(512:ℕ):ℝ)^2 = 3*2^18 by norm_num,
      log_mul (by norm_num) (by positivity),log_pow]
    norm_num
  rw [ht]
  refine ⟨rfl,?_,?_,?_,?_⟩ <;>
    linarith [exp_one_lt_d9,exp_neg_one_lt_d9,log_two_gt_d9,log_two_lt_d9]

theorem figure_first {N : ℕ} {v u : Point} {A : Labels}
    (h₁ : ratio N 512 v u A 1 = 3/8) (h₂ : ratio N 512 v u A 2 = 1/9) :
    First N 512 v u A 2 := by
  obtain ⟨_,_,_,h₃,h₄⟩ := figure_stop
  refine ⟨⟨by decide,le_of_eq_of_le h₂ h₃.le⟩,?_⟩
  rintro j hj ⟨hj',he⟩
  rw [show j = 1 by omega,h₁] at he
  exact (not_le_of_gt h₄) he

theorem figure_rows :
    let W : Finset Point := {(4,1),(4,2),(5,3),(6,4),(6,5),(5,6),(4,7),(5,8)}
    W.card = 8 ∧ (W.image Prod.snd).card = 8 ∧ blockGap (4,1) (5,8) = 7 := by
  decide

theorem figure_crossings :
    let W : Finset Point := {(2,3),(2,4),(2,5),(7,3),(7,4),(7,5),
      (3,2),(4,2),(5,2),(6,2),(3,6),(4,6),(5,6),(6,6)}
    W.card = 14 ∧ (7,4) ∈ W ∧ (4,2) ∈ W ∧ blockGap (7,4) (4,2) = 3 ∧
      blockGap (4,4) (4,2) = 2 ∧ ∀ x ∈ W, 2 ≤ blockGap (4,4) x := by
  decide

theorem figure_diagonal :
    let C : Finset Point := {(4,4),(5,5),(6,6)}
    let P : Finset Point := {(2,1),(3,3),(8,5),(6,8),(9,9)}
    island touch C ∧ C.card = 3 ∧ P.card = 5 ∧ (P.image Prod.snd).card = 5 ∧
    3*C.card = 9 ∧ ∀ p ∈ P, near p C := by
  dsimp only
  constructor
  · refine ⟨⟨(4,4),by decide⟩,?_⟩
    intro a ha b hb f hf
    have hm (x : Point) (hx : x ∈ ({(4,4),(5,5),(6,6)} : Finset Point)) :
        f x ↔ f (5,5) := by
      apply hf _ hx _ (by decide)
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> unfold touch <;> decide
    exact (hm _ ha).trans (hm _ hb).symm
  · unfold near
    decide

end
end Paper.ReviewWhole
