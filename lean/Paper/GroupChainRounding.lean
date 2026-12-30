import Paper.GroupChainSweep
import Paper.BandChainRounding
import Paper.RoundingBridge

/-!
# Local rounding costs for a grouped partition

The probability law and the normalized moving-window rule may be arbitrary.
The joint-mass term uses the number of bits in each actual moving window.
-/

set_option autoImplicit false
namespace Paper.GroupChain
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.FinitePrecision
open Paper.BandChain (transitionCost transitionCost_eq)
noncomputable section

variable {L N D m b : ℕ} {p : (Site L → Bool) → ℝ} {q : WindowRule L}

theorem rounded_tv (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      ((∑ i ∈ T, rowShift p T P w i) + ∑ i ∈ T, blockShift p T P w i) / 2 +
      ∑ i ∈ T, transitionCost p q (retainedWindow T w i) i := by
  refine (RoundingBridge.tv_additive hp hs q T w).trans (add_le_add ?_ ?_)
  · linarith [rowSampler_tv P hp hs T w]
  · exact le_of_eq (sum_congr rfl fun i _ => (transitionCost_eq p q _ i).symm)

theorem rounded_tv_of_accuracy (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hq : LocalAccuracy p q m b)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      ((∑ i ∈ T, rowShift p T P w i) + ∑ i ∈ T, blockShift p T P w i) / 2 +
      ∑ i ∈ T, ((2 : ℝ)^(retainedWindow T w i).card * (1 / 2^m) + 1 / 2^b) := by
  refine (rounded_tv P hp hs q T w).trans (add_le_add le_rfl (sum_le_sum ?_))
  intro i _
  rw [transitionCost_eq]
  exact window_average hs hq _ _

end
end Paper.GroupChain
