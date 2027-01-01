import Paper.NewFiniteCancellation
import Paper.RouteEstimatesMasks
import Paper.SquareFarExpansion

/-!
# SM S11. Retained TV, masked output TV and the sequential bound

All three quantities refer to the same rectangular law, window and mask
distribution. Common fills preserve TV at a fixed mask. After the mask is
hidden, opposite signed discrepancies can cancel at a given output. The
last-row statistic is not substituted for the full prediction sum.
-/

set_option autoImplicit false
namespace Paper.NewFinite
open Finset Paper.RouteEstimates.Rectangle Paper.ObservableMean
open Paper.Empirical.Patch Paper.Sampler Paper.ChannelsConcrete
open FinalLayer (tv push)
noncomputable section

variable {r c : ℕ} {P : Law r c} {μ : Masks r c → ℝ} {q : ℝ}

/-- Both kernels keep all coordinates outside the loss mask. -/
def target (P : Law r c) (q : ℝ) (S : Masks r c) : Law r c :=
  push (marginalDist P (retained S)) (fillKernel q S)

def approxLaw (P : Law r c) (w : ℕ) (q : ℝ) (S : Masks r c) : Law r c :=
  push (proposal P embed (retained S) w) (fillKernel q S)

def conditionalTV (P : Law r c) (w : ℕ) (S : Masks r c) : ℝ :=
  tv (marginalDist P (retained S)) (proposal P embed (retained S) w)

def retainedMean (P : Law r c) (μ : Masks r c → ℝ) (w : ℕ) : ℝ :=
  mean μ (conditionalTV P w)

def outputTV (P : Law r c) (μ : Masks r c → ℝ) (w : ℕ) (q : ℝ) : ℝ :=
  tv (push μ (target P q)) (push μ (approxLaw P w q))

def predictionSum (P : Law r c) (μ : Masks r c → ℝ) (w : ℕ) : ℝ :=
  mean μ (fun S => ∑ i ∈ retained S, delta P S w i)

/-- The discrepancy of the two complete strings is taken only after
averaging out the entire mask. The charge for the lost coordinates vanishes
for a known mask, even with deterministic replacements. -/
theorem mask_identity (P : Law r c) (w : ℕ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (S : Masks r c) :
    tv (target P q S) (approxLaw P w q S) = conditionalTV P w S :=
  Paper.SquareFar.tv_fill_eq hq.1 hq.2 S _ _

theorem decomposition (P : Law r c) (w : ℕ) (hμ : ∀ S, 0 ≤ μ S)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    retainedMean P μ w = outputTV P μ w q + overlap μ (target P q) (approxLaw P w q) := by
  have h := hidden_index hμ (target P q) (approxLaw P w q)
  simp_rw [mask_identity P w hq] at h
  exact h

/-- Strict improvement is equivalent to opposite signed contributions from
two masks at a single observed string. -/
theorem strict_iff (P : Law r c) (w : ℕ) (hμ : ∀ S, 0 ≤ μ S)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    outputTV P μ w q < retainedMean P μ w ↔ ∃ x,
      (∃ S, 0 < μ S * (target P q S x - approxLaw P w q S x)) ∧
      (∃ T, μ T * (target P q T x - approxLaw P w q T x) < 0) := by
  rw [decomposition P w hμ hq,lt_add_iff_pos_right,overlap_pos]

/-- Circuitwise inequality for every nonnegative mask law, including
fixed-cardinality and independent Bernoulli masks. -/
theorem comparison (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (w : ℕ)
    (hμ : ∀ S, 0 ≤ μ S) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ outputTV P μ w q ∧ outputTV P μ w q ≤ retainedMean P μ w ∧
    retainedMean P μ w ≤ predictionSum P μ w := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num),?_,?_⟩
  · rw [decomposition P w hμ hq]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => cancelled_nonneg _)
  · exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (retained_tv hp sp S w) (hμ S)

/-- Missing targets contribute zero. The right side sums over all sites,
without a divisor by the length of the final row. -/
theorem prediction_display (P : Law r c) (μ : Masks r c → ℝ) (w : ℕ) :
    predictionSum P μ w = ∑ i, mean μ (fun S => delta P S w i) := by
  rw [predictionSum]
  unfold mean
  rw [sum_comm (s := (univ : Finset (Cell r c)))]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  refine congrArg (μ S * ·) (sum_subset (subset_univ _) fun i h hi => ?_)
  exact missing P S w (by_contra fun hs => hi (mem_sdiff.mpr ⟨h,hs⟩))

end
end Paper.NewFinite
