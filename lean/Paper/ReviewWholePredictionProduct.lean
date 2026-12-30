import Paper.ReviewWholePredictionPatch

/-!
# S9. Composing the patch predictions

The conditional TV estimator uses one positive part after multiplying
the individual patch ratios. The proof includes the common restoration
bits and then averages the same estimator over the readout masks.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Prediction

open Finset FinalLayer Paper.Circuit Paper.ObservableMean
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {V : R → Type}
  [∀ k, DecidableEq (V k)] [∀ k, Fintype (V k)] {L : ℕ}
  (gs : List (Instruction V)) (loc : ∀ k, V k ↪ Site L) (r : R → ℕ) (w : ℕ)

/-- For fixed gates, faults and mask, run the prediction independently
in each patch. The first physical row may differ between patches. -/
def patchDraw (T : Mask V) (z : ∀ k, ↥(T k) → Bool) :=
  ∏ k, rowDriver (loc k) (T k) (r k) w (bornProb (patchState gs k)) (z k)

def patchRatio (T : Mask V) (z : ∀ k, ↥(T k) → Bool) :=
  ∏ k, rowRatio (loc k) (T k) (r k) w (bornProb (patchState gs k)) (z k)

section Fixed
variable (T : Mask V)
  (hRows : ∀ k, ∀ i ∈ T k, r k ≤ (loc k i).1.val ∧ (loc k i).1.val ≤ r k+w+1)
include hRows

theorem patch_proposal : patchDraw gs loc r w T = proposed gs loc T w := by
  funext z
  exact prod_congr rfl fun k _ => congrFun (row_proposal (loc k) (T k) (r k) w
    (bornProb_nonneg _) (patch_sum gs k) (hRows k)) (z k)

theorem patch_identity (z : ∀ k, ↥(T k) → Bool) :
    patchDraw gs loc r w T z * patchRatio gs loc r w T z = exactLaw gs T z := by
  rw [patch_proposal gs loc r w T hRows,proposed,patchRatio,← prod_mul_distrib]
  exact prod_congr rfl fun k _ => row_identity (loc k) (T k) (r k) w
    (bornProb_nonneg _) (patch_sum gs k) (hRows k) (z k)

/-- The quotient is only taken at outputs of nonzero proposal mass. -/
theorem patch_likelihood (z : ∀ k, ↥(T k) → Bool) (hz : patchDraw gs loc r w T z ≠ 0) :
    patchRatio gs loc r w T z = exactLaw gs T z / patchDraw gs loc r w T z := by
  rw [← patch_identity gs loc r w T hRows,mul_div_cancel_left₀ _ hz]

/-- The `maximum(0, 1-prod(ratios))` score for one matched mask and
fault record has the advertised conditional mean. -/
theorem patch_mean :
    mean (patchDraw gs loc r w T) (fun z => max 0 (1 - patchRatio gs loc r w T z)) =
      tv (exactLaw gs T) (proposed gs loc T w) := by
  rw [← conditional_mean gs loc T w,← patch_proposal gs loc r w T hRows]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : patchDraw gs loc r w T z = 0
  · simp [hz]
  · simp only [shortfall,patch_likelihood gs loc r w T hRows z hz]

end Fixed

/-- Cancellation for the actual biased replacement law, even when some
replacement bit values have zero probability. -/
theorem patch_restored (q : Rates V) (S : Mask V)
    (hRows : ∀ k, ∀ i ∈ keep S k, r k ≤ (loc k i).1.val ∧ (loc k i).1.val ≤ r k+w+1)
    (y : Outcome V) (hy : push (patchDraw gs loc r w (keep S)) (restore q S) y ≠ 0) :
    patchRatio gs loc r w (keep S) (fun k => Sampler.restrict (keep S k) (y k)) =
      push (exactLaw gs (keep S)) (restore q S) y /
        push (patchDraw gs loc r w (keep S)) (restore q S) y := by
  rw [restore_value] at hy
  rw [restore_value,restore_value,mul_div_mul_right _ _ (right_ne_zero_of_mul hy)]
  exact patch_likelihood gs loc r w (keep S) hRows _ (left_ne_zero_of_mul hy)

variable (hRows : ∀ k i, r k ≤ (loc k i).1.val ∧ (loc k i).1.val ≤ r k+w+1)
include hRows

/-- Draw the mask, run the shortcut, then fill the erased wires. -/
theorem sample_eq (γ q : Rates V) :
    push (masks γ) (fun S => push (patchDraw gs loc r w (keep S)) (restore q S)) =
      sample gs loc γ q w := by
  have h (S : Mask V) := patch_proposal gs loc r w (keep S) (fun k i _ => hRows k i)
  simp only [h,sample]

/-- Averaging the score from the array implementation gives the same
estimate as the original proposal for all independent patch masks. -/
theorem estimate_eq (γ : Rates V) :
    mean (masks γ) (fun S => mean (patchDraw gs loc r w (keep S))
      (fun z => max 0 (1 - patchRatio gs loc r w (keep S) z))) =
        estimate gs loc γ w := by
  refine sum_congr rfl fun S _ => ?_
  exact congrArg (masks γ S * ·) ((patch_mean gs loc r w (keep S)
    (fun k i _ => hRows k i)).trans (conditional_mean gs loc (keep S) w).symm)

end
end Paper.Empirical.Patch.Prediction
