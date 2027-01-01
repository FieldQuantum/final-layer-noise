import Paper.ReviewIterateFigures

/-!
# Figure 4a. Exact intervals from the two plotted mean errors

Use the decimal encodings in Exp6 at fixed mask sizes four and eight.
Clearing a common scale and exponentiating an interpolation comparison
reduces the bounds to integer powers. No approximation to the real
logarithm enters the proof.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Figures
open Real Paper.Empirical.Fit
noncomputable section

theorem fraction_scale {a b t c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) :
    fraction (a/c) (b/c) (t/c) = fraction a b t := by
  rw [fraction,fraction,log_div ha hc,log_div hb hc,log_div ht hc]
  simp only [sub_sub_sub_cancel_right]

theorem fraction_lower {a b t r s : ℕ} (hb : 0 < b) (hba : b < a) (ht : 0 < t)
    (hpos : 0 < r+s) (h : t^(r+s) ≤ a^r * b^s) :
    (s:ℝ) / (r+s : ℕ) ≤ fraction a b t := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha' : (0:ℝ) < a := by exact_mod_cast (hb.trans hba)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have he := Real.log_le_log (pow_pos ht' (r+s))
    (show (t:ℝ)^(r+s) ≤ (a:ℝ)^r * (b:ℝ)^s by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at he
  rw [fraction,div_le_div_iff₀ (by exact_mod_cast hpos)
    (sub_pos.mpr (log_lt_log hb' (by exact_mod_cast hba)))]
  push_cast at he ⊢
  linarith

theorem fraction_upper {a b t r s : ℕ} (hb : 0 < b) (hba : b < a) (ht : 0 < t)
    (hpos : 0 < r+s) (h : a^r * b^s ≤ t^(r+s)) :
    fraction a b t ≤ (s:ℝ) / (r+s : ℕ) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha' : (0:ℝ) < a := by exact_mod_cast (hb.trans hba)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have he := Real.log_le_log (mul_pos (pow_pos ha' r) (pow_pos hb' s))
    (show (a:ℝ)^r * (b:ℝ)^s ≤ (t:ℝ)^(r+s) by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at he
  rw [fraction,div_le_div_iff₀ (sub_pos.mpr (log_lt_log hb' (by exact_mod_cast hba)))
    (by exact_mod_cast hpos)]
  push_cast at he ⊢
  linarith

def widthEight : ℝ := interpolate 3 4 0.05203090946033139 0.03971286613663811 0.05

def widthFour : ℝ := interpolate 4 6 0.05711775534941299 0.045685244934493344 0.05

theorem width_eight : widthEight ∈ Set.Icc (3.14:ℝ) 3.15 := by
  have lo := fraction_lower (a:=5203090946033139) (b:=3971286613663811)
    (t:=5000000000000000) (r:=43) (s:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have hi := fraction_upper (a:=5203090946033139) (b:=3971286613663811)
    (t:=5000000000000000) (r:=17) (s:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  rw [widthEight,interpolate,
    show (0.05203090946033139:ℝ) = 5203090946033139 / 100000000000000000 by norm_num,
    show (0.03971286613663811:ℝ) = 3971286613663811 / 100000000000000000 by norm_num,
    show (0.05:ℝ) = 5000000000000000 / 100000000000000000 by norm_num,
    fraction_scale (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num at lo hi
  constructor <;> linarith

theorem width_four : widthFour ∈ Set.Icc (5.19:ℝ) 5.20 := by
  have lo := fraction_lower (a:=57117755349412990) (b:=45685244934493344)
    (t:=50000000000000000) (r:=81) (s:=119) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have hi := fraction_upper (a:=57117755349412990) (b:=45685244934493344)
    (t:=50000000000000000) (r:=2) (s:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  rw [widthFour,interpolate,
    show (0.05711775534941299:ℝ) = 57117755349412990 / 1000000000000000000 by norm_num,
    show (0.045685244934493344:ℝ) = 45685244934493344 / 1000000000000000000 by norm_num,
    show (0.05:ℝ) = 50000000000000000 / 1000000000000000000 by norm_num,
    fraction_scale (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num at lo hi
  constructor <;> linarith

theorem exp6_costs :
    10^17 < proxy widthEight ∧ proxy widthEight < 3*10^17 ∧
    7*10^21 < proxy widthFour ∧ proxy widthFour < 15*10^21 ∧
    65536 < proxy widthFour / proxy widthEight ∧
      proxy widthFour / proxy widthEight < 131072 :=
  five_orders width_eight width_four

end
end Paper.ReviewIterate.Figures
