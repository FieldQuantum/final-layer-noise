import Paper.ArxivRevealPrefix

/-!
# SM S3, lines 340–357. Rounding in the one-site comparison

At the current site insert the exact moving-window kernel. First keep the
entire prefix in the TV sum, then marginalize only the rounding term to
the actual retained window. No grouping of rows or width restriction is
used. All costs are in bit units.
-/

set_option autoImplicit false
namespace Paper.ArxivReveal
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.BandChain
noncomputable section

variable {L : ℕ} {p : (Site L → Bool) → ℝ} {q : WindowRule L}
  {T : Finset (Site L)} {i : Site L}

/-- Sum over true prefixes with a given window, including a strict
restriction to the Born support. Taking H = B gives the window form. -/
theorem rounding_prefix (hp : ∀ x, 0 ≤ p x) (q : WindowRule L)
    {B H : Finset (Site L)} (hB : B ⊆ H) (i : Site L) :
    transitionCost p q B i =
      ∑ u ∈ univ.filter (fun u => 0 < marginalDist p H u), marginalDist p H u *
        |condBitOn p B i (pad H u) true - q.kernel B i (pad H u) true| := by
  have hr : Reads H (fun x => |condBitOn p B i x true - q.kernel B i x true|) := by
    intro x y h
    have h' : agreeOn B x y := fun v hv => h v (hB hv)
    dsimp only
    rw [condBitOn_congr h',q.kernel_congr h']
  rw [transitionCost_eq,positive_records hp hr]
  refine sum_congr rfl fun x _ => ?_
  simp only [condBitOn,WindowRule.kernel,bit,ite_true,sub_sub_sub_cancel_left]
  rw [abs_sub_comm]

/-- The triangle inequality at the current site before summing over
retained sites. It holds even when the suffix uses rounded transitions. -/
theorem prefix_triangle (hp : ∀ x, 0 ≤ p x) (q : WindowRule L) (w : ℕ) (hi : i ∈ T) :
    q.delta p T w i / 2 ≤ deltaSite p T w i / 2 + transitionCost p q (retainedWindow T w i) i := by
  let B := retainedWindow T w i
  have hB : B ⊆ T ∩ pastOf i := inter_subset_inter Subset.rfl (windowOf_subset_pastOf w i)
  change _ ≤ (WindowRule.exactRule hp).delta p T w i / 2 + transitionCost p q B i
  rw [prefix_cost hp q w hi,prefix_cost hp (WindowRule.exactRule hp) w hi,
    rounding_prefix hp q hB,← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ (condBitOn p B i _ true) _)
    (mem_filter.mp hu).2.le

/-- Entire row-major sweep, with the exact one-site window error and
the true-record transition error shown separately. -/
theorem rounded_sliding (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      (∑ i ∈ T, deltaSite p T w i) / 2 +
        ∑ i ∈ T, transitionCost p q (retainedWindow T w i) i := by
  have hz : (∑ i ∈ T, q.delta p T w i) = ∑ i, q.delta p T w i :=
    sum_subset (subset_univ T) (fun i _ h => by rw [WindowRule.delta,if_neg h])
  refine (q.law_tv_bound hp hs T w).trans ?_
  rw [← hz,sum_div,sum_div,← sum_add_distrib]
  exact sum_le_sum fun _ hi => prefix_triangle hp q w hi

/-- For exact positive-mass transitions, arbitrary fallback at zero Born
weight preserves the sliding-window law (RouteTableau.fallback_independent).
This estimate uses only agreement on the positive-mass records. -/
theorem on_support (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (w : ℕ)
    (hq : ∀ i ∈ T, ∀ x, 0 < marginalOn p (retainedWindow T w i) x →
      q.prob (retainedWindow T w i) i x = condFalseOn p (retainedWindow T w i) i x) :
    tv (marginalDist p T) (q.law T w) ≤ (∑ i ∈ T, deltaSite p T w i) / 2 := by
  refine (rounded_sliding hp hs q T w).trans_eq ?_
  rw [add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  rw [rounding_prefix hp q Subset.rfl]
  refine sum_eq_zero fun z hz => ?_
  rw [WindowRule.kernel,hq i hi _ (mem_filter.mp hz).2]
  simp [condBitOn]

/-- Each window is charged its own record count. No positive lower
bound on the probability of a conditioning record is needed. -/
theorem sliding_accuracy {m b : ℕ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : FinitePrecision.LocalAccuracy p q m b) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      (∑ i ∈ T, deltaSite p T w i) / 2 +
        ∑ i ∈ T, ((2:ℝ)^(retainedWindow T w i).card * (1 / 2^m) + 1 / 2^b) := by
  refine (rounded_sliding hp hs q T w).trans (add_le_add le_rfl (sum_le_sum ?_))
  intro i _
  rw [transitionCost_eq]
  exact FinitePrecision.window_average hs hq _ _

end
end Paper.ArxivReveal
