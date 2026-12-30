import Paper.RouteStatisticsEnvelope

/-!
# Figure 4a. The measured domain and inclusion rule

On every plotted grid the prediction errors remain strictly decreasing
throughout their reported intervals. The plotted trials are exactly those for which a first crossing
exists for every allowed perturbation. The only saturated case clamps
at width one. Neither a floor nor an extrapolation creates a crossing.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Paper.ReviewIterate.Windows
noncomputable section

variable {t : Trial}

def lastEntry (t : Trial) := t.atIndex (t.rows.length - 1)

private theorem terminal : ∀ t ∈ attempts,
    (t ∈ accepted ↔ value .plus (lastEntry t) ≤ t.target) ∧
    (∀ e ∈ t.rows, e.w ≤ (lastEntry t).w) ∧
    0 < t.rows.length := by
  decide +kernel

/-- Checking the last measured width suffices for the archived grid. -/
theorem last_rule (ht : t ∈ attempts) :
    lastEntry t ∈ t.rows ∧ (∀ e ∈ t.rows, e.w ≤ (lastEntry t).w) ∧
    (t ∈ accepted ↔ score .plus (lastEntry t) ≤ t.goal) := by
  obtain ⟨ha, he, hn⟩ := terminal t ht
  refine ⟨?_, he, ?_⟩
  · rw [lastEntry, Trial.atIndex, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  · rw [ha, score, Trial.goal, div_le_div_iff_of_pos_right (by norm_num)]
    exact Nat.cast_le.symm

private theorem separated : ∀ t ∈ accepted, ∀ a ∈ t.rows, ∀ b ∈ t.rows,
    a.w < b.w → value .plus b < value .minus a := by
  decide +kernel

theorem decreasing (ht : t ∈ accepted) {y : Entry → ℝ} (hy : Within t y)
    {a b : Entry} (ha : a ∈ t.rows) (hb : b ∈ t.rows) (hw : a.w < b.w) :
    y b < y a := by
  have hl := (abs_le.mp (hy a ha)).1
  have hu := (abs_le.mp (hy b hb)).2
  have h : score .plus b < score .minus a :=
    div_lt_div_of_pos_right (by exact_mod_cast separated t ht a ha b hb hw) (by norm_num)
  rw [(shifts ht hb).2.2, (shifts ht ha).2.1] at h
  linarith only [hl, hu, h]

theorem selection (ht : t ∈ attempts) :
    t ∈ accepted ↔ ∀ y, Within t y → ∃ x, IsLeast (feasible t y) x := by
  constructor
  · intro ha y hy
    obtain ⟨x, hx, _⟩ := envelope ha hy
    exact ⟨x, hx⟩
  · intro h
    by_contra hn
    have hbad : t ∈ attempts.filter (fun v => !hasBars v) := by
      simp [accepted, ht] at hn
      simp [ht, hn]
    rw [omitted_curve.1, List.mem_singleton] at hbad
    subst t
    have hp : Within omitted (score .plus) := by
      intro e _
      have hval : score .plus e = score .center e + uncertainty e := by
        simp only [score, value, uncertainty, Nat.cast_add, add_div]
      rw [hval, add_sub_cancel_left, abs_of_nonneg (by unfold uncertainty; positivity)]
    obtain ⟨x, hx⟩ := h _ hp
    have hm := hx.1
    rw [omitted_curve.2.2.2.2.2] at hm
    exact hm

theorem omitted_endpoint :
    omitted.goal = 0.02 ∧ (lastEntry omitted).w = 22 ∧
    score .plus (lastEntry omitted) = 0.0200791710410916768 ∧
    0.02 < score .plus (lastEntry omitted) := by
  have h : value .plus (lastEntry omitted) = 200791710410916768000 := by decide +kernel
  rw [goal_percent, score, h]
  exact ⟨by norm_num [omitted], by decide +kernel, by norm_num, by norm_num⟩

def saturated : Trial := ⟨192,24,5⟩

theorem saturation :
    accepted.filter (fun t => t.idx .minus == 0) = [saturated] ∧
    ∀ y, Within saturated y → IsLeast (feasible saturated y) 1 ∧
      work saturated.n 1 = 824633720832 := by
  refine ⟨by decide +kernel, fun y hy => ?_⟩
  obtain ⟨x, hx, h, _⟩ := envelope (by decide +kernel : saturated ∈ accepted) hy
  have hd (s : Shift) : saturated.width s = 1 := by
    have hz : saturated.idx s = 0 := by cases s <;> decide +kernel
    have hw : (saturated.right s).w = 1 := by cases s <;> decide +kernel
    rw [Trial.width, if_pos hz, hw, Nat.cast_one]
  rw [hd, hd, Set.Icc_self, Set.mem_singleton_iff] at h
  subst x
  refine ⟨hx, ?_⟩
  rw [work, if_pos (show saturated.n = 192 from rfl),
    show 20 + 8 * (1:ℝ) = (28:ℕ) by norm_num, Real.rpow_natCast]
  norm_num [saturated]

end
end Paper.RouteStatistics
