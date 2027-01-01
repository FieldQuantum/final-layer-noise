import Paper.RouteS11NumbersPressure
import Paper.DepthProofRounding
import Paper.DepthProofExactSchedule
import Paper.DepthProofCostSeries
import Mathlib.Data.Rat.Floor

/-!
# Printed parameters for the unrounded S11 schedule

The checked integer recurrence first rounds each pressure upwards.
The exact analytic iterate lies within a single relative interval
throughout the six phases. Both endpoints give the same displayed
columns, including the floor of the independently computed margin.
-/

set_option autoImplicit false

namespace Paper.DepthProof.ExactSchedule
open Paper.DepthCount.Walk Paper.DepthNumbers Paper.DepthProof.Precision
noncomputable section

private theorem lower_step {c : ℕ} (hc : Scheduled c) (m : ℕ) {y : ℝ} {z : ℚ}
    (hy : (1 - 1/10^12) * (z:ℝ) < y) :
    (1 - 1/10^12) * (phase ((c:ℚ)/1000) m z:ℝ) < step 1 c m y := by
  have hp : (0:ℝ) < c := by exact_mod_cast (show 0 < c by have := code_ge hc; omega)
  have ht : 0 < theta c := by unfold theta; positivity
  have h₁ := pow_pos (pairRatio_pos ht) m
  have h₂ := pow_le_one₀ (pairRatio_pos ht).le (pairRatio_le ht) (n := m)
  have he : (phase ((c:ℚ)/1000) m z:ℝ) = pressure ((c:ℚ)/1000) +
      ((z:ℝ) - pressure ((c:ℚ)/1000)) * pairRatio (theta c)^m := by
    unfold phase theta pairRatio
    push_cast
    rfl
  rw [he,step,show shift 1 = 0 by simp [shift],add_zero]
  linarith only [mul_lt_mul_of_pos_right hy h₁,
    mul_le_mul_of_nonneg_right (pressure_interval hc).1.le (sub_nonneg.mpr h₂)]

def baselineLower (τ : ℕ) : ℚ := (1 - 1/10^12) * baseline τ

/-- Enclosure for the analytic Y, including the empty-boundary length. -/
theorem value_interval {τ : ℕ} (hτ : Admissible τ) :
    (baselineLower τ:ℝ) < value 1 τ ∧ value 1 τ ≤ (baseline τ:ℝ) := by
  refine ⟨?_,le_baseline hτ⟩
  unfold baselineLower
  push_cast
  simp only [baseline,value,run]
  apply lower_step (c := 1300) (by decide)
  apply lower_step (c := 1214) (by decide)
  apply lower_step (c := 1127) (by decide)
  apply lower_step (c := 1040) (by decide)
  apply lower_step (c := 954) (by decide)
  apply lower_step (c := 867) (by decide)
  norm_num [startCost]

def analyticMargin (b : Band) : ℝ :=
  let r := table b
  996/1000 * (rate r.τ:ℝ) - (wire r.τ:ℝ) * r.p -
    min (15 / (379/100)) (15 * 6000 / (r.a:ℝ)) -
      max (value 1 r.τ - 2100) 0 / r.a

private theorem lower_checks (b : Band) :
    let r := table b
    let Y := baselineLower r.τ
    2100 < Y ∧ (⌈Y⌉:ℚ) = r.Y ∧
    (⌊1000 * margin r Y⌋:ℚ)/1000 = r.Δ ∧
    r.Δ ≤ DepthCount.fineMargin b ∧ margin r Y < DepthCount.fineMargin b + 1/10^6 := by
  cases b <;> decide +kernel

theorem value_gt (b : Band) : 2100 < value 1 (table b).τ :=
  lt_trans (by exact_mod_cast (lower_checks b).1) (value_interval (.inr ⟨b,rfl⟩)).1

theorem margin_interval (b : Band) :
    let r := table b
    (DepthCount.actualMargin b:ℝ) ≤ analyticMargin b ∧
      analyticMargin b < (margin r (baselineLower r.τ):ℝ) := by
  intro r
  have ha : 0 < (r.a:ℝ) := by exact_mod_cast (table_certificate b).1
  obtain ⟨hl,hu⟩ := value_interval (τ := r.τ) (.inr ⟨b,rfl⟩)
  unfold analyticMargin DepthCount.actualMargin margin
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr (value_gt b).le)]
  push_cast
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_right hu _) ha.le) _,
    sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right hl _) ha) _⟩

private theorem floor_scaled {s t : ℝ} (h : s ≤ t) :
    (⌊1000*s⌋:ℚ)/1000 ≤ (⌊1000*t⌋:ℚ)/1000 :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_left h (by norm_num)))) (by norm_num)

private theorem floor_scaled_cast (a : ℚ) : ⌊1000*(a:ℝ)⌋ = ⌊1000*a⌋ := by
  rw [← show ((1000*a:ℚ):ℝ) = 1000 * (a:ℝ) by push_cast; rfl,Rat.floor_cast]

/-- The real analytic recursion gives the ten printed rows even if no
upward rounding is used until the final three columns. -/
theorem analytic_columns (b : Band) :
    let r := table b
    (⌈value 1 r.τ⌉:ℚ) = r.Y ∧ (⌈1000*wire r.τ⌉:ℚ)/1000 = r.C ∧
      (⌊1000*analyticMargin b⌋:ℚ)/1000 = r.Δ := by
  intro r
  obtain ⟨hl,hu⟩ := value_interval (τ := r.τ) (.inr ⟨b,rfl⟩)
  obtain ⟨hy,hc,hd⟩ := displayed_columns b
  obtain ⟨_,hy',hd',_⟩ := lower_checks b
  obtain ⟨hm,hm'⟩ := margin_interval b
  have h₁ := floor_scaled hm
  have h₂ := floor_scaled hm'.le
  rw [floor_scaled_cast] at h₁ h₂
  refine ⟨?_,hc,le_antisymm (h₂.trans_eq hd') (hd.symm.trans_le h₁)⟩
  have h := Int.ceil_mono hl.le
  have h' := Int.ceil_mono hu
  rw [Rat.ceil_cast] at h h'
  exact le_antisymm ((Int.cast_le.mpr h').trans_eq hy) (hy'.symm.trans_le (Int.cast_le.mpr h))

theorem analytic_bounds (b : Band) :
    let r := table b
    value 1 r.τ < (r.Y:ℝ) ∧ wire r.τ < r.C ∧ (r.Δ:ℝ) < analyticMargin b ∧
    (DepthCount.fineMargin b:ℝ) < analyticMargin b ∧
    analyticMargin b < (DepthCount.fineMargin b:ℝ) + 1/10^6 := by
  intro r
  obtain ⟨hm,hm'⟩ := margin_interval b
  obtain ⟨_,_,_,hd,hi⟩ := lower_checks b
  have hl := ((Rat.cast_lt (K := ℝ)).mpr (DepthCount.fine_table b).1).trans_le hm
  have hu := hm'.trans ((Rat.cast_lt (K := ℝ)).mpr hi)
  push_cast at hu
  exact ⟨(le_baseline (.inr ⟨b,rfl⟩)).trans_lt (Rat.cast_lt.mpr (table_baseline b).2.1),
    (table_certificate b).2.2.2.1,(Rat.cast_le.mpr hd).trans_lt hl,hl,hu⟩

theorem analytic_empty :
    1976 < value 1 486 ∧ value 1 486 < 1977 ∧ ⌈value 1 486⌉ = 1977 := by
  obtain ⟨hl,hu⟩ := value_interval (τ := 486) (.inl rfl)
  have hlo := lt_trans (show (1976:ℝ) < baselineLower 486 by
    exact_mod_cast (show 1976 < baselineLower 486 by decide +kernel)) hl
  have hhi := hu.trans_lt (show (baseline 486:ℝ) < 1977 by exact_mod_cast empty_baseline)
  exact ⟨hlo,hhi,Int.ceil_eq_iff.mpr (by norm_num; exact ⟨hlo,hhi.le⟩)⟩

/-- Identifying the minimizing row in the analytic margin with the
positive part in SM 3254, before rounding any pressure. -/
theorem analytic_minimum :
    900647935/10^10 < analyticMargin .b1 ∧ analyticMargin .b1 < 900647945/10^10 ∧
    (table .b1).τ = 448 ∧ ∀ b, b ≠ .b1 → analyticMargin .b1 < analyticMargin b := by
  obtain ⟨hl,hu⟩ := margin_interval .b1
  have hf := (Rat.cast_lt (K := ℝ)).mpr DepthCount.minimum.1
  have hg := (Rat.cast_lt (K := ℝ)).mpr
    (show margin (table .b1) (baselineLower (table .b1).τ) < 900647945/10^10 by decide +kernel)
  push_cast at hf hg
  have hhi := hu.trans hg
  refine ⟨hf.trans_le hl,hhi,rfl,?_⟩
  intro b hb
  have h : 1/10 < DepthCount.fineMargin b := by
    cases b
    · exact False.elim (hb rfl)
    all_goals decide +kernel
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h'
  exact lt_trans (lt_trans hhi (by norm_num : (900647945:ℝ)/10^10 < 1/10))
    (h'.trans (analytic_bounds b).2.2.2.1)

private theorem shell_cost (b : Band) {F h : ℝ} (hF : ((table b).a:ℝ) ≤ F)
    (hh : h ≤ 6000) :
    let r := table b
    shellCharge F (rate r.τ) h ≤ min (15/(379/100)) (15*6000/(r.a:ℝ)) * F := by
  intro r
  have ha : 0 < (r.a:ℝ) := by exact_mod_cast (table_certificate b).1
  have hf := ha.le.trans hF
  have hl : (15:ℝ) ≤ 379/100*(rate r.τ:ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr (table_certificate b).2.2.1
    push_cast at h'
    exact h'
  have hp := charge_at_peak hf hl hh
  rw [min_mul_of_nonneg _ _ hf]
  refine le_min ((hp.trans (min_le_right _ _)).trans_eq ?_)
    ((hp.trans (min_le_left _ _)).trans ?_)
  · ring
  have hr := mul_le_mul_of_nonneg_left hF (show 0 ≤ 15*6000/(r.a:ℝ) by positivity)
  rwa [div_mul_cancel₀ _ ha.ne'] at hr

/-- The two scalar comparisons in SM 3245–3247 with the unrounded Y.
Every printed margin still leaves strict slack for a nonempty boundary. -/
theorem margin_chain (b : Band) {x B ℓ F h : ℝ} (hx : 1 ≤ x)
    (hF : ((table b).a:ℝ) ≤ F) (hh : h ≤ 6000)
    (hs : B*ℓ ≤ Real.sqrt x * ((table b).p:ℝ) * F) :
    let r := table b
    let Y := value 1 r.τ
    let U := max (996/1000*F) (379/100*h)
    let V := Y + x*((wire r.τ:ℝ) * r.p * F - (rate r.τ:ℝ) * U)
    Y + (wire r.τ:ℝ) * Real.sqrt x * B * ℓ - x * (rate r.τ:ℝ) * U ≤ V ∧
      V ≤ x * (2100-15*h-analyticMargin b*F) ∧
      x * (2100-15*h-analyticMargin b*F) < x * (2100-15*h-(r.Δ:ℝ)*F) ∧
      x * (2100-15*h-(r.Δ:ℝ)*F) < x * (2100-15*h) := by
  intro r Y U V
  have ha : 0 < (r.a:ℝ) := by exact_mod_cast (table_certificate b).1
  have hf := ha.trans_le hF
  have hx' := zero_lt_one.trans_le hx
  have hd : 0 < (r.Δ:ℝ) := by
    exact_mod_cast (show 0 < (table b).Δ by cases b <;> decide +kernel)
  have hw := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (wire_pos r.τ).le (Real.sqrt_nonneg x))
  have he : (wire r.τ:ℝ) * Real.sqrt x * (Real.sqrt x * (r.p:ℝ) * F) =
      x * ((wire r.τ:ℝ) * r.p * F) := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (Real.sqrt x) (Real.sqrt x), ← sq,
      Real.sq_sqrt hx'.le]
    ring
  rw [he] at hw
  have hY : 2100 < Y := value_gt b
  have hy := mul_le_mul_of_nonneg_left hF (div_nonneg (sub_nonneg.mpr hY.le) ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at hy
  have hcost := shell_cost b hF hh
  unfold shellCharge at hcost
  have hbase : Y + ((wire r.τ:ℝ)*r.p*F - (rate r.τ:ℝ)*U) ≤
      2100-15*h-analyticMargin b*F := by
    unfold analyticMargin
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr hY.le)]
    unfold U
    linarith only [hy,hcost]
  refine ⟨?_,?_,mul_lt_mul_of_pos_left
    (sub_lt_sub_left (mul_lt_mul_of_pos_right (analytic_bounds b).2.2.1 hf) _) hx',
    mul_lt_mul_of_pos_left (sub_lt_self _ (mul_pos hd hf)) hx'⟩
  · unfold V
    linarith only [hw]
  · unfold V
    linarith only [mul_le_mul_of_nonneg_left hbase hx'.le,
      le_mul_of_one_le_left (show 0 ≤ Y by linarith only [hY]) hx]

end
end Paper.DepthProof.ExactSchedule
