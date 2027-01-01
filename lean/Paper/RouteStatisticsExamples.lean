import Paper.RouteStatisticsEnvelope

/-!
# Main text Figure 4a. Quantitative error bars for the five-decade example

The two reported replacement rates are rounded from eight and four
erasures on 192 sites. Each of the six width bounds comes from integer
power comparisons on the corresponding archived grid entries. Raising the
work to the thousandth power also permits an integer comparison at every
endpoint of the width enclosures. No logarithms are evaluated numerically.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Real Paper.ReviewIterate Paper.ReviewIterate.Windows Paper.Empirical.Fit
noncomputable section

def exampleTrial (k : ℕ) : Trial := ⟨192, k, 5⟩

def costAt (k : ℕ) (s : Shift) : ℝ := work 192 ((exampleTrial k).width s)

theorem rates :
    |(8 : ℝ) / 192 - 0.04| < 0.005 ∧ |(4 : ℝ) / 192 - 0.02| < 0.005 ∧
    (exampleTrial 8).goal = 0.05 ∧ (exampleTrial 4).goal = 0.05 := by
  rw [goal_percent, goal_percent]
  norm_num [exampleTrial, abs_of_pos]

private def powerCost (m : ℕ) := 3072^1000 * 2^(20000 + 8*m)

private theorem power_work (m : ℕ) :
    work 192 (m/1000) ^ 1000 = (powerCost m : ℝ) := by
  rw [work, if_pos rfl, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (20 + 8*((m:ℝ)/1000)) * ((1000 : ℕ) : ℝ) = ((20000 + 8*m : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  unfold powerCost
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [Nat.cast_ofNat, show (16:ℝ) * 192 = 3072 by norm_num]

private theorem work_tick {m lo hi : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((m:ℝ)/1000) (((m+1:ℕ):ℝ)/1000))
    (hl : lo^1000 ≤ powerCost m) (hu : powerCost (m+1) ≤ hi^1000) :
    work 192 x ∈ Set.Icc (lo:ℝ) (hi:ℝ) := by
  have hp (z : ℝ) : 0 ≤ work 192 z := by unfold work; positivity
  constructor
  · apply le_trans _ (work_mono 192 hx.1)
    apply (pow_le_pow_iff_left₀ (by positivity) (hp _) (by decide : (1000:ℕ) ≠ 0)).mp
    rw [power_work]
    exact_mod_cast hl
  · apply le_trans (work_mono 192 hx.2)
    apply (pow_le_pow_iff_left₀ (hp _) (by positivity) (by decide : (1000:ℕ) ≠ 0)).mp
    rw [power_work]
    exact_mod_cast hu

private abbrev CellTest (a b t d j : ℕ) :=
  let r := d * 1000 - (j+1)
  0 < b ∧ b < a ∧ 0 < t ∧ j < d * 1000 ∧
  t^(r+1+j) ≤ a^(r+1) * b^j ∧ a^r * b^(j+1) ≤ t^(r+(j+1))

private theorem cell {a b t d j : ℕ} (h : CellTest a b t d j) :
    d * fraction ((a:ℝ)/10^22) ((b:ℝ)/10^22) ((t:ℝ)/10^22) ∈
      Set.Icc ((j:ℝ)/1000) (((j+1:ℕ):ℝ)/1000) := by
  obtain ⟨hb, hba, ht, hj, hl, hu⟩ := h
  have ha := hb.trans hba
  rw [Figures.fraction_scale (by positivity) (by positivity) (by positivity) (by positivity)]
  let r := d * 1000 - (j+1)
  have hd : 0 < d := by omega
  have h₁ := Figures.fraction_lower (r := r+1) (s := j) hb hba ht (by omega) hl
  have h₂ := Figures.fraction_upper (r := r) (s := j+1) hb hba ht (by omega) hu
  rw [show r+1+j = d*1000 by omega, div_le_iff₀ (by positivity)] at h₁
  rw [show r+(j+1) = d*1000 by omega, le_div_iff₀ (by positivity)] at h₂
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

private abbrev CostTest (k : ℕ) (s : Shift) (j lo hi : ℕ) :=
  let t := exampleTrial k
  let a := t.left s
  let b := t.right s
  let m := a.w * 1000 + j
  t.idx s ≠ 0 ∧ a.w < b.w ∧
  CellTest (value s a) (value s b) t.target (b.w - a.w) j ∧
  lo^1000 ≤ powerCost m ∧ powerCost (m+1) ≤ hi^1000

private theorem cost_test {k j lo hi : ℕ} {s : Shift} (h : CostTest k s j lo hi) :
    costAt k s ∈ Set.Icc (lo:ℝ) (hi:ℝ) := by
  obtain ⟨hn, hw, hc, hl, hu⟩ := h
  apply work_tick _ hl hu
  have h' := cell hc
  rw [Nat.cast_sub hw.le] at h'
  rw [Trial.width, if_neg hn, interpolate, score, score, Trial.goal]
  obtain ⟨h₁, h₂⟩ := h'
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-- Bounds in FLOPs per sample, with the order lower bar, mean, upper bar. -/
theorem eight_costs :
    costAt 8 .minus ∈ Set.Icc ((870*10^14:ℕ):ℝ) ((876*10^14:ℕ):ℝ) ∧
    costAt 8 .center ∈ Set.Icc ((122*10^15:ℕ):ℝ) ((123*10^15:ℕ):ℝ) ∧
    costAt 8 .plus ∈ Set.Icc ((170*10^15:ℕ):ℝ) ((172*10^15:ℕ):ℝ) :=
  ⟨cost_test (j := 86) (by decide +kernel), cost_test (j := 147) (by decide +kernel),
    cost_test (j := 207) (by decide +kernel)⟩

theorem four_costs :
    costAt 4 .minus ∈ Set.Icc ((442*10^19:ℕ):ℝ) ((445*10^19:ℕ):ℝ) ∧
    costAt 4 .center ∈ Set.Icc ((102*10^20:ℕ):ℝ) ((103*10^20:ℕ):ℝ) ∧
    costAt 4 .plus ∈ Set.Icc ((238*10^20:ℕ):ℝ) ((240*10^20:ℕ):ℝ) :=
  ⟨cost_test (j := 1040) (by decide +kernel), cost_test (j := 1191) (by decide +kernel),
    cost_test (j := 1344) (by decide +kernel)⟩

theorem example_ratio :
    82000 < costAt 4 .center / costAt 8 .center ∧
    costAt 4 .center / costAt 8 .center < 85000 := by
  obtain ⟨hl, hu⟩ := four_costs.2.1
  obtain ⟨hl', hu'⟩ := eight_costs.2.1
  norm_num at hl hu hl' hu'
  have hp : 0 < costAt 8 .center := by linarith only [hl']
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hl, hu, hl', hu']

/-- Deterministic sensitivity over the one-standard-error intervals on
both input grids. Nothing is assumed about dependence between the grids. -/
theorem ratio_range {c₄ c₈ : ℝ}
    (h₄ : c₄ ∈ costs (exampleTrial 4)) (h₈ : c₈ ∈ costs (exampleTrial 8)) :
    25000 < c₄ / c₈ ∧ c₄ / c₈ < 280000 := by
  have hb {c : ℝ} {k : ℕ} (ht : exampleTrial k ∈ accepted)
      (hc : c ∈ costs (exampleTrial k)) :
      costAt k .minus ≤ c ∧ c ≤ costAt k .plus :=
    ⟨(sharp_bars ht).1.2 hc, (sharp_bars ht).2.2 hc⟩
  obtain ⟨h₁, h₂⟩ := hb (by decide +kernel) h₄
  obtain ⟨h₃, h₄⟩ := hb (by decide +kernel) h₈
  have hl := four_costs.1.1.trans h₁
  have hu := h₂.trans four_costs.2.2.2
  have hl' := eight_costs.1.1.trans h₃
  have hu' := h₄.trans eight_costs.2.2.2
  norm_num at hl hu hl' hu'
  have hp : 0 < c₈ := by linarith only [hl']
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hl, hu, hl', hu']

end
end Paper.RouteStatistics
