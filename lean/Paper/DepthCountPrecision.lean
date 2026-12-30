import Paper.DepthCountPressure

/-!
# Additional numerical conclusions of SM S11

The log enclosure has enough precision to determine every strict area
test exactly. The pressure endpoints and the margins shown here use
the same walk counts and rational recursion as the main calculation.
-/
set_option autoImplicit false

namespace Paper.DepthCount

open Paper.DepthNumbers

namespace Walk
open Kernel

private theorem upper_cut (c : ℕ) (hc : Scheduled c) :
    ∀ m : Fin 105, c*m.val*10^7 < (cut c m.val+1)*6931471803 := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem cut_exact {c m : ℕ} (hc : Scheduled c) (hm : m ≤ 104) (A : ℤ) :
    (cut c m:ℤ) < A ↔ theta c * m < (A:ℝ) * Real.log 2 := by
  refine ⟨?_,fun h => cut_lt h⟩
  intro ha
  have h := upper_cut c hc ⟨m,by omega⟩
  have hr : (c:ℝ)*m*10^7 < ((cut c m:ℝ)+1)*6931471803 := by exact_mod_cast h
  have hb : (cut c m:ℝ)+1 ≤ (A:ℝ) := by
    exact_mod_cast (show (cut c m:ℤ)+1 ≤ A by omega)
  have hl := mul_le_mul_of_nonneg_right hb (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show (0:ℝ) ≤ (cut c m:ℝ)+1 by positivity)
  unfold theta
  linarith only [hr,hl,hu]

theorem loop_mem_exact {c m : ℕ} (hc : Scheduled c) (hm : m ≤ 104) (w : Path) :
    w ∈ loopSet c m ↔ w ∈ paths horizontal m ∧ x w = 0 ∧ y w = 0 ∧
      theta c*m < (area w:ℝ)*Real.log 2 := by
  rw [mem_loopSet,cut_exact hc hm]

theorem arc_mem_exact (P : Mode) {c m : ℕ} (hc : Scheduled c) (hm : m ≤ 56) (w : Path) :
    w ∈ arcSet P c m ↔ w ∈ paths P m ∧ y w = 0 ∧ normalLast w = true ∧
      theta c*m < (area w:ℝ)*Real.log 2 := by
  rw [mem_arcSet,cut_exact hc (by omega : m ≤ 104)]

noncomputable def pressureCost (c : ℕ) : ℝ :=
  Real.log 2 + (487872000:ℝ)^2*c0 c + 4*487872000*c1 c + 4*c2 c

theorem endpoints : pressureCost 867 < 396500000000 ∧ pressureCost 1300 < 6984/100 := by
  constructor
  · refine lt_of_le_of_lt (pressure_bounds 867 (by unfold Scheduled; decide)).2 ?_
    exact_mod_cast (show pressure (867/1000) < (396500000000:ℚ) by decide +kernel)
  · refine lt_of_le_of_lt (pressure_bounds 1300 (by unfold Scheduled; decide)).2 ?_
    have h := (Rat.cast_lt (K := ℝ)).mpr
      (show pressure (1300/1000) < (6984/100:ℚ) by decide +kernel)
    push_cast at h ⊢
    exact h

theorem script_word_size (n : ℕ) (hn : n ≤ 104) :
    (4:ℚ)*(214/100)^n < 2^120 := by
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 214/100) hn)
      (by norm_num : (0:ℚ) ≤ 4)) (by decide +kernel)

end Walk

/-- A sharper gap than required for the two-copy shell count. -/
theorem joint_exponent_fine :
    (15/16 - Real.log 2) * 6000 - 5 * 2200 / 8 -
      Real.log 15 - 4 * Real.log 6000 > 5361080744/100000000 := by
  have h₁ : Real.log 15 < 2708050201103/10^12 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 15)).mpr
    have he := lt_exp_cert (x := 2708050201103/10^12) (q := 15) (by decide +kernel)
    push_cast at he
    exact he
  have h₂ : Real.log 6000 < 8699514748211/10^12 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 6000)).mpr
    have he := lt_exp_cert (x := 8699514748211/10^12) (q := 6000) (by decide +kernel)
    push_cast at he
    exact he
  linarith only [log_two_upper,h₁,h₂]

theorem fresh_quadratic :
    Real.log (fairMoment (2*(κ:ℝ))) ≤ (κ:ℝ) + (κ:ℝ)^2/2 ∧
    Real.log (4/3) + (κ:ℝ) + (κ:ℝ)^2/2 < 364/1000 := by
  constructor
  · refine ((Real.log_lt_iff_lt_exp (fairMoment_pos _)).mpr ?_).le
    have hi := exp_neg_lt_cert (x := -(2*κ)) (q := 1156271/1000000) (by decide +kernel)
    have lo := lt_exp_cert (x := κ+κ^2/2) (q := 1078137/1000000) (by decide +kernel)
    push_cast at hi lo
    rw [neg_neg] at hi
    unfold fairMoment
    linarith only [hi,lo]
  · unfold κ
    push_cast
    linarith only [log_four_three_upper]

def fineMargin : Band → ℚ
  | .b1 => 90064/10^6
  | .b2 => 114892/10^6
  | .b3 => 155580/10^6
  | .b4 => 153794/10^6
  | .b5 => 171686/10^6
  | .b6 => 159514/10^6
  | .b7 => 219988/10^6
  | .b8 => 235174/10^6
  | .b9 => 223164/10^6
  | .b10 => 159468/10^6

def actualMargin (b : Band) := margin (table b) (baseline (table b).τ)

theorem fine_table (b : Band) :
    fineMargin b < actualMargin b ∧ actualMargin b < fineMargin b + 1/10^6 ∧
    actualMargin .b1 ≤ actualMargin b := by
  cases b <;> decide +kernel

/-- The smallest margin occurs uniquely at τ = 448. -/
theorem minimum :
    900647935/10^10 < actualMargin .b1 ∧ actualMargin .b1 < 900647945/10^10 ∧
    ∀ b, actualMargin b ≤ actualMargin .b1 → (table b).τ = 448 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro b
  cases b <;> decide +kernel

theorem empty_rounding : 1976963025233 / 10^9 < baseline 486 ∧
    baseline 486 < 1976963025234 / 10^9 := by decide +kernel

end Paper.DepthCount
