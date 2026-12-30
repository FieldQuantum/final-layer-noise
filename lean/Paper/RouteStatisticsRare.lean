import Paper.RouteCliffordSampling
import Paper.ReviewIterateCrossing

/-!
# SM S10 and Figure 4b. Rare-event and zero-mean error bars

The Clifford code returns twice the sum of the conditional errors. A
batch with at most one such unit has a standard error exactly equal to
its mean. In this special case each observed upper bound is also the
exact retained TV before mixing over flags and masks. These equalities
are about the sampled trajectories only.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Finset Paper.ObservableMean Paper.Empirical Paper.RouteClifford
noncomputable section

def half (k : ℕ) : ℝ := (k : ℝ) / 2

theorem rare_units {C : ℕ} (k : Fin C → ℕ) (hc : 1 < C) (hs : (∑ i, k i) ≤ 1) :
    (∀ i, violation (k i) = half (k i)) ∧
    empirical violation k = empirical half k ∧
    circuitSE half k = empirical half k := by
  have ht (i : Fin C) : k i ≤ 1 :=
    (single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ i)).trans hs
  have he (i : Fin C) : violation (k i) = half (k i) := (violation_bound _).2.mpr (ht i)
  refine ⟨he, by simp only [empirical, he], ?_⟩
  have h₂ : (∑ i, (k i)^2) = ∑ i, k i := by
    refine sum_congr rfl fun i _ => ?_
    have hi := ht i
    interval_cases k i <;> decide
  obtain ⟨ha, hv⟩ := integer_statistics id k hc
  simp only [id_eq, h₂] at ha hv
  apply (sq_eq_sq₀ (by unfold circuitSE; positivity : 0 ≤ circuitSE half k)
    (by unfold empirical half; positivity : 0 ≤ empirical half k)).mp
  unfold half
  rw [ha, hv]
  have h : (1 : ℝ) < C := by exact_mod_cast hc
  have hn := (sub_pos.mpr h).ne'
  rcases (show (∑ i, k i) = 0 ∨ (∑ i, k i) = 1 by omega) with hz | hz
  · rw [hz]
    norm_num
  · rw [hz, Nat.cast_one]
    field_simp
    ring

/-- Last point at width 12, side 32, with eight or sixteen losses. -/
theorem rare_bars (eight sixteen : Fin 1024 → ℕ)
    (h8 : empirical half eight = 0.00048828125) (h16 : empirical half sixteen = 0) :
    empirical violation eight = 0.00048828125 ∧ circuitSE half eight = 0.00048828125 ∧
    empirical violation sixteen = 0 ∧ circuitSE half sixteen = 0 := by
  have h₁ : (∑ i, eight i) = 1 := by
    have ha := (integer_statistics id eight (by decide)).1
    change empirical half eight = ((∑ i, eight i : ℕ) : ℝ) / (2 * (1024 : ℕ)) at ha
    exact_mod_cast (show ((∑ i, eight i : ℕ) : ℝ) = 1 by norm_num at ha ⊢; linarith)
  have h₂ : (∑ i, sixteen i) = 0 := by
    have ha := (integer_statistics id sixteen (by decide)).1
    change empirical half sixteen = ((∑ i, sixteen i : ℕ) : ℝ) / (2 * (1024 : ℕ)) at ha
    exact_mod_cast (show ((∑ i, sixteen i : ℕ) : ℝ) = 0 by norm_num at ha ⊢; linarith)
  obtain ⟨_,ha,hb⟩ := rare_units eight (by decide) h₁.le
  obtain ⟨_,hc,hd⟩ := rare_units sixteen (by decide) (by omega)
  exact ⟨ha.trans h8, hb.trans h8, hc.trans h16, hd.trans h16⟩

open Paper.ReviewIterate.Crossing in
/-- Across the eighty equal-rate samples, only the final noise value on
the largest lattice is plotted at the artificial floor. -/
theorem zero_index (i : Paper.Empirical.QEC.Size) :
    (trace true i).counts.length = 10 ∧
    ∀ j : Fin 10, (trace true i).counts[j.val]? = some 0 ↔
      (sites i = 4096 ∧ j.val = 9) := by
  cases i <;> decide +kernel

open Paper.ReviewIterate.Crossing in
/-- The only zero point in the equal-rate plot is a zero sample mean
at 4096 sites. The nonzero plotting floor does not enter the estimate. -/
theorem figure_floor (k : Fin 512 → ℕ)
    (hk : ∑ i, k i = (trace true .l64).counts.getLast?.getD 1) :
    (trace true .l64).trials = 512 ∧
    axis .l64 ((grid true).getLast?.getD 0) = 11/40960 ∧
    empirical half k = 0 ∧ circuitSE half k = 0 ∧ empirical violation k = 0 := by
  have hz : (∑ i, k i) = 0 := hk.trans (by decide +kernel)
  have hmean : empirical half k = 0 := by
    have h := (integer_statistics id k (by decide)).1
    simp only [id_eq, hz, Nat.cast_zero, zero_div] at h
    exact h
  obtain ⟨_, ha, hb⟩ := rare_units k (by decide) (by omega)
  refine ⟨rfl, ?_, hmean, hb.trans hmean, ha.trans hmean⟩
  rw [show (grid true).getLast?.getD 0 = 110000 by decide +kernel, axis,
    show sites .l64 = 4096 by decide +kernel]
  norm_num

end
end Paper.RouteStatistics
