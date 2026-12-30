import Paper.ReviewWholeHole
import Paper.ReviewWholeRate
import Paper.ReviewWholeLimits

/-! # Constants in the two stopping regimes and the covering series -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer Filter Topology
open Paper.CoarseGrid
open Paper.CycleCircuit.Local (threshold)
open Paper.CycleCircuit.Exposed (records_scale)
open Paper.ShellTransfer (shapeTerm exact_shape)
noncomputable section

variable {d : ℕ}

theorem quarter_regime (hd : threshold ≤ d) :
    Variable.Width d (K_of_d d) := by
  have h := records_scale hd
  have h' : 100000000 * (K_of_d d:ℝ)^2 ≤ d := by exact_mod_cast h
  refine ⟨hd,K_of_d_pow_ge d,by omega,?_⟩
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num))
    (sq_nonneg (K_of_d d:ℝ))
  linarith [sq_nonneg (K_of_d d:ℝ)]

/-- Entropy from the nonempty neighbor lists and copy assignments. -/
theorem thirty {a c : ℝ} {m w : ℕ}
    (hm : m ≤ 25*w) (ha : log 30 ≤ a / 100) (hc : c ≤ a / 100) :
    (15:ℝ)^m * (2^m * (8 * exp (-a * w / 2))) =
      8 * 30^m * exp (-a * w / 2) ∧
    8 * 30^m * exp (-a * w / 2) ≤ 8 * exp (-(a/50-log 30) * m) ∧
    8 * exp (-(a/50-log 30) * m) ≤ 8 * exp (-c)^m := by
  have ha' : 0 ≤ a := by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 30)]
  have hm' : (m:ℝ) ≤ 25*w := by exact_mod_cast hm
  refine ⟨?_,?_,?_⟩
  · rw [show (30:ℝ) = 15 * 2 by norm_num,mul_pow]
    ring
  · have he : (30:ℝ)^m = exp (m * log 30) := by
      rw [exp_nat_mul,exp_log (by norm_num)]
    rw [he,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hm' ha'])) (by norm_num)
  · rw [← exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right (show c ≤ a/50-log 30 by linarith)
        (Nat.cast_nonneg (α := ℝ) m)])) (by norm_num)

theorem log_thirty (hd : threshold ≤ d) :
    log 30 ≤ (d:ℝ)/100000/100 ∧ log 30 ≤ (d:ℝ)/92160/100 := by
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<30),
    Paper.CycleCircuit.Exposed.large hd]

/-- The half-argument majorant in the text sums to 66. -/
theorem shape_majorant {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    let a := fun n : ℕ => (2*((n:ℝ)+1)+1)^2 * (1/2:ℝ)^n
    HasSum a 66 ∧ (∑' n : ℕ, shapeTerm x n) ≤ x * ∑' n, a n := by
  intro a
  have h := (exact_shape (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left 2
  have ha : HasSum a 66 := by
    convert h using 1
    · funext n
      unfold a shapeTerm
      rw [pow_succ]
      ring
    · norm_num
  refine ⟨ha,?_⟩
  rw [← tsum_mul_left]
  have hs := (exact_shape hx (by linarith)).summable
  refine hs.tsum_le_tsum ?_ ((ha.mul_left x).summable)
  intro n
  unfold a shapeTerm
  rw [pow_succ x n,mul_comm x,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx hu n) hx) (sq_nonneg _)

theorem activity_formula (a : ℝ) :
    √(2*exp (-a)) = √2 * exp (-a/2) := by
  rw [Real.sqrt_mul (by norm_num),show exp (-a) = exp (-a/2)^2 by rw [sq,← exp_add,add_halves],
    Real.sqrt_sq (exp_pos _).le]

theorem activity_vanishes {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => 64 * √(√(2 * exp (-(c * d))))) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => c * (d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  simpa [Function.comp_def] using (((he.const_mul 2).sqrt).sqrt.const_mul 64)

end
end Paper.ReviewWhole
