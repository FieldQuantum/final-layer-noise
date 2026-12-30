import Paper.RouteStatisticsCurve

/-!
# Figure 4a. Propagation of reported one-standard-error bars

The bars are deterministic extrema over pointwise one-standard-error
intervals on the archived grid. This construction does not assign a
simultaneous coverage probability, or require independent data across
widths. A trial with no upper crossing is explicitly excluded.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Paper.ReviewIterate.Windows
noncomputable section

variable {t : Trial} {e : Entry}

def uncertainty (e : Entry) : ℝ := (e.se : ℝ) / 10^22

def Within (t : Trial) (y : Entry → ℝ) : Prop :=
  ∀ e ∈ t.rows, |y e - score .center e| ≤ uncertainty e

private theorem grids : ∀ t ∈ accepted,
    Grid t .minus ∧ Grid t .center ∧ Grid t .plus := by
  decide +kernel

theorem plotted_first (ht : t ∈ accepted) (s : Shift) :
    IsLeast (feasible t (score s)) (t.width s) := by
  obtain ⟨_, hm, hc, hp, _, _⟩ := checked t ht
  obtain ⟨gm, gc, gp⟩ := grids t ht
  cases s
  · exact first_width hm gm
  · exact first_width hc gc
  · exact first_width hp gp

/-- In particular neither integer truncation of the lower endpoint nor
the numerical plotting floor at 10^(-12) affects these measurements. -/
theorem shifts (ht : t ∈ accepted) (he : e ∈ t.rows) :
    (1 : ℝ) / 10^12 < score .minus e ∧
    score .minus e = score .center e - uncertainty e ∧
    score .plus e = score .center e + uncertainty e := by
  have h := (checked t ht).1 e he
  change 10^10 < e.m - e.se at h
  have hn : e.se ≤ e.m := by omega
  have hv : ((10^10 : ℕ) : ℝ) < ((e.m - e.se : ℕ) : ℝ) := by exact_mod_cast h
  simp only [score, value, uncertainty, Nat.cast_sub hn, Nat.cast_add]
  rw [Nat.cast_sub hn] at hv
  norm_num at hv
  exact ⟨by linarith only [hv], by ring, by ring⟩

theorem endpoints (ht : t ∈ accepted) : Within t (score .minus) ∧ Within t (score .plus) := by
  have hu (e : Entry) : 0 ≤ uncertainty e := by unfold uncertainty; positivity
  constructor
  · intro e he
    rw [(shifts ht he).2.1, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (hu e)]
  · intro e he
    rw [(shifts ht he).2.2, add_sub_cancel_left, abs_of_nonneg (hu e)]

/-- The same pair of costs bounds the first crossings of *all* curves
inside the pointwise error bars, even if their crossing segments differ. -/
theorem envelope (ht : t ∈ accepted) {y : Entry → ℝ} (hy : Within t y) :
    ∃ x, IsLeast (feasible t y) x ∧
      x ∈ Set.Icc (t.width .minus) (t.width .plus) ∧
      work t.n x ∈ Set.Icc (work t.n (t.width .minus)) (work t.n (t.width .plus)) := by
  apply first_between (plotted_first ht .minus) (plotted_first ht .plus)
  intro e he
  obtain ⟨hp, hlo, hhi⟩ := shifts ht he
  obtain ⟨hl, hu⟩ := abs_le.mp (hy e he)
  exact ⟨lt_trans (by norm_num) hp, by linarith only [hlo, hl], by linarith only [hhi, hu]⟩

def costs (t : Trial) : Set ℝ :=
  {c | ∃ y, Within t y ∧ ∃ x, IsLeast (feasible t y) x ∧ work t.n x = c}

/-- The interval cannot be made smaller on the basis of the specified
pointwise bounds alone. Both extremes are attained. -/
theorem sharp_bars (ht : t ∈ accepted) :
    IsLeast (costs t) (work t.n (t.width .minus)) ∧
    IsGreatest (costs t) (work t.n (t.width .plus)) := by
  have bounded : costs t ⊆
      Set.Icc (work t.n (t.width .minus)) (work t.n (t.width .plus)) := by
    rintro _ ⟨y, hy, x, hx, rfl⟩
    obtain ⟨w, hw, _, h⟩ := envelope ht hy
    rwa [hx.unique hw]
  obtain ⟨hm, hp⟩ := endpoints ht
  exact ⟨⟨⟨_, hm, _, plotted_first ht .minus, rfl⟩, fun _ h => (bounded h).1⟩,
    ⟨⟨_, hp, _, plotted_first ht .plus, rfl⟩, fun _ h => (bounded h).2⟩⟩

def omitted : Trial := ⟨192, 1, 2⟩

/-- At one loss and the two-percent target the missing upper endpoint
is a property of the entire interpolated curve, including width 22.
The center and lower endpoint both lie on the last measured segment. -/
theorem omitted_curve :
    attempts.filter (fun t => !hasBars t) = [omitted] ∧
    IsLeast (feasible omitted (score .minus)) (omitted.width .minus) ∧
    IsLeast (feasible omitted (score .center)) (omitted.width .center) ∧
    omitted.width .minus ∈ Set.Icc (20 : ℝ) 22 ∧
    omitted.width .center ∈ Set.Icc (20 : ℝ) 22 ∧
    feasible omitted (score .plus) = ∅ := by
  have hk : Bracket omitted .minus ∧ Grid omitted .minus ∧
      Bracket omitted .center ∧ Grid omitted .center := by decide +kernel
  obtain ⟨hm, gm, hc, gc⟩ := hk
  refine ⟨coverage.2.1, first_width hm gm, first_width hc gc, (specification hm).1,
    (specification hc).1, empty_of_above ?_ ?_⟩
  · rw [goal_percent]
    norm_num [omitted]
  · intro e he
    exact div_lt_div_of_pos_right (by exact_mod_cast coverage.2.2.1 e he) (by norm_num)

end
end Paper.RouteStatistics
