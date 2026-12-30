import Paper.BandChainSweep
import Paper.FinitePrecision

/-!
# Rounding inside the physical-order comparison

The extra error due to replacing a true moving-window transition is paid
under the true marginal of the moving window. Its cardinality therefore
controls the joint-mass accuracy budget even for the two-order proof.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.Sampler
open Paper.BandGeometry Paper.FinitePrecision
noncomputable section

variable {L d m b : ℕ} {p : (Site L → Bool) → ℝ} {q : WindowRule L}

/-- Binary TV for the transition at i, averaged over the true record on A. -/
def transitionCost (p : (Site L → Bool) → ℝ) (q : WindowRule L)
    (A : Finset (Site L)) (i : Site L) : ℝ :=
  ∑ z : ↥A → Bool, marginalDist p A z *
    |condFalseOn p A i (pad A z) - q.prob A i (pad A z)|

theorem transitionCost_eq (p : (Site L → Bool) → ℝ) (q : WindowRule L)
    (A : Finset (Site L)) (i : Site L) :
    transitionCost p q A i = ∑ x, p x * |condFalseOn p A i x - q.prob A i x| := by
  apply records_marginal p A (f := fun x => |condFalseOn p A i x - q.prob A i x|)
  intro x y h
  dsimp only
  rw [condFalseOn_congr h, q.congr h]

theorem rounded_shift (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    shift p (extendedWindow T d w i) i (rule q T w i) ≤
      rowShift p T d w i + 2 * transitionCost p q (retainedWindow T w i) i := by
  rw [rowShift_eq hd hN hp, transitionCost_eq, shift, shift, Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  let A := retainedWindow T w i
  refine (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (condSpinOn p A i x) _) (hp x)).trans_eq ?_
  have he : condSpinOn p A i x - (2 * rule q T w i x - 1) =
      2 * (condFalseOn p A i x - q.prob A i x) := by
    unfold condSpinOn rule A
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_add, mul_left_comm (p x) 2]
  rfl

/-- S6c with a separate additive term for the implemented transitions. -/
theorem rounded_tv (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      ((∑ i ∈ T, rowShift p T d w i) + ∑ i ∈ T, blockShift p T d w i) / 2 +
      ∑ i ∈ T, transitionCost p q (retainedWindow T w i) i := by
  have h := (sweep_shifts hd hN hp hs q T w).trans
    (sum_le_sum fun i _ => add_le_add le_rfl (rounded_shift hd hN hp q T w i))
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at h
  linarith

/-- Separate joint-mass and finite-coin budgets for each actual window. -/
theorem rounded_tv_of_accuracy (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hq : LocalAccuracy p q m b)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      ((∑ i ∈ T, rowShift p T d w i) + ∑ i ∈ T, blockShift p T d w i) / 2 +
      ∑ i ∈ T, ((2 : ℝ)^(retainedWindow T w i).card * (1 / 2^m) + 1 / 2^b) := by
  refine (rounded_tv hd hN hp hs q T w).trans (add_le_add le_rfl (sum_le_sum ?_))
  intro i _
  rw [transitionCost_eq]
  exact window_average hs hq _ _

end
end Paper.BandChain
