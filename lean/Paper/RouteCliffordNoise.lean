import Paper.RouteClifford
import Paper.EmpiricalReplay

/-!
# Figure 4b. From the elimination count to TV with two noise rates

For each reset history and retained mask the integer produced by the
binary replay gives the exact retained TV as well as the sum used by
the paper. Once reset histories and masks are hidden, convexity bounds
the physical TV by the average of these exact retained distances.
-/

set_option autoImplicit false

namespace Paper.RouteClifford

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
open Paper.Empirical.Binary Paper.Empirical.Suffix Paper.Heterogeneous
noncomputable section

variable {L : ℕ}

/-- Probability of leaving the affine support after missing `k` constraints. -/
def violation (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ k

/-- The conditional error sum is sharp exactly for zero or one miss. -/
theorem violation_bound (k : ℕ) :
    violation k ≤ (k : ℝ) / 2 ∧ (violation k = (k : ℝ) / 2 ↔ k ≤ 1) := by
  by_cases hk : k ≤ 1
  · interval_cases k <;> norm_num [violation]
  · have h : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hs : violation k < (k : ℝ) / 2 :=
      (sub_lt_self 1 (by positivity : 0 < (1 / 2 : ℝ)^k)).trans_le (by linarith)
    exact ⟨hs.le, iff_of_false hs.ne hk⟩

theorem violation_dichotomy (k : ℕ) :
    if k = 0 then violation k = 0 else violation k ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  split
  · simp [violation, *]
  · rename_i hk
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
      (show 1 ≤ k by omega)
    rw [pow_one] at h
    exact ⟨by unfold violation; linarith, sub_lt_self _ (by positivity)⟩

/-- Elimination on the reset tableau counts exactly the missed sites. -/
theorem hits_card (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    (misses (directions (run gs).law) T w).card = hits (table gs) T w := by
  have he := (half_count (run gs).law_nonneg (run gs).law_sum (run_spectrum gs) T w).symm.trans
    (run_hits gs T w)
  apply Nat.cast_injective (R := ℝ)
  linarith only [he]

theorem trajectory_tv (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist (run gs).law T) (rowSampler (run gs).law T w) =
      violation (hits (table gs) T w) := by
  rw [(retained_tv (run gs).law_nonneg (run gs).law_sum (run_spectrum gs) T w).2,
    hits_card, violation]

theorem replay_hits {C : Replay.Decoder} (hC : Replay.Correct C)
    (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    Replay.count (gs.map (Replay.encode C)) T w = hits (table gs) T w := by
  have he := (Replay.count_eq hC gs T w).trans (run_hits gs T w)
  apply Nat.cast_injective (R := ℝ)
  linarith only [he]

/-- The same integer determines TV, the event of a positive TV, and
whether the paper's upper bound is attained on this trajectory. -/
theorem replay_tv {C : Replay.Decoder} (hC : Replay.Correct C)
    (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    let k := Replay.count (gs.map (Replay.encode C)) T w
    let d := tv (marginalDist (run gs).law T) (rowSampler (run gs).law T w)
    d = 1 - (1 / 2 : ℝ) ^ k ∧
      (if k = 0 then d = 0 else d ∈ Set.Ico (1 / 2 : ℝ) 1) ∧
      (d = (∑ i ∈ T, bitError (run gs).law T w i) ↔ k ≤ 1) := by
  intro k d
  unfold d k
  rw [replay_hits hC, trajectory_tv, run_hits]
  exact ⟨rfl, violation_dichotomy _, (violation_bound _).2⟩

/-- Average exact retained error. The gate parameters are physical
nonidentity fault probabilities, the readout parameters are flip rates. -/
def retainedMean (p q : ℝ) (w : ℕ) (gs : List (Operation (Site L))) : ℝ :=
  ∑ b : Fin gs.length → Bool, flagWeight p b *
    ∑ S : Finset (Site L), maskWeight (2*q) S *
      violation (hits (table (marked gs b)) (univ \ S) w)

/-- Two separate inequalities distinguish the loss due to mixing from the
loss due to replacing the exact violation probability by the sum of the
conditional errors. The rates may be chosen separately. -/
theorem physical (gs : List (Operation (Site L))) (w : ℕ)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    tv (target p q gs) (sampler p q w gs) ≤ retainedMean p q w gs ∧
      retainedMean p q w gs ≤ population p q w gs := by
  have h : 2*q ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  constructor
  · rw [target_flags, sampler, retainedMean]
    apply (tv_mix (flag_nonneg hp) _ _).trans
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (flag_nonneg hp b)
    rw [flips_eq, filled]
    simp_rw [← trajectory_tv]
    exact common_mask_tv h (fun _ => le_rfl) (fun _ => h.2) (fun _ => by
      norm_num [Set.mem_Icc]) _ _
  · refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (flag_nonneg hp b)
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (violation_bound _).1 ?_
    exact mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)

/-- The two experiments at depth ten and width eight, with the same physical
error rate at gates and readout in one, and noiseless gates in the other. -/
theorem figure_four (U : Fin (circuitEdges L 10).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1/2)) :
    let gs := lattice U hu
    (tv (target r r gs) (sampler r r 8 gs) ≤ retainedMean r r 8 gs ∧
      retainedMean r r 8 gs ≤ population r r 8 gs) ∧
    (tv (push (circuitBorn L 10 U) (flips r)) (sampler 0 r 8 gs) ≤ retainedMean 0 r 8 gs ∧
      retainedMean 0 r 8 gs ≤ population 0 r 8 gs) := by
  intro gs
  rw [← target_readout r U hu]
  exact ⟨physical gs 8 ⟨hr.1, hr.2.trans (by norm_num)⟩ hr,
    physical gs 8 (by norm_num [Set.mem_Icc]) hr⟩

end
end Paper.RouteClifford
