import Paper.ReviewWholeSize

/-!
# SM S3, absorption at variable width

The rate 1/23040 is reduced to 1/46080 at the stopping time.
Counting all records then gives 1/92160, exactly one quarter of the
local rate. Combining the two copies costs the last factor of 100.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset Real FinalLayer
open Paper.CycleCircuit.Exposed (tolerance log_six large records records_card)
open Paper.CycleCircuit.Local (depth_large log_large)
noncomputable section

variable {d K N : ℕ} {v u : Point}

namespace Width

theorem tolerance_mul (h : Width d K) :
    tolerance K * log (d:ℝ) ≤ 1 / 100000000000 := by
  have hk := h.cell_large
  have hl := h.log_cell
  have h₀ : 0 < (K:ℝ) := by positivity
  have h₁ : 0 < ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K/8)
  have h₂ : (K:ℝ) ≤ 16 * ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : K ≤ 16 * (K/8))
  have h₃ : log (3*(K:ℝ)^2) ≤ 3 * log (K:ℝ) := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₄ : 0 ≤ log (K:ℝ) := by linarith
  have h₆ := mul_le_mul h₃ h.log_bound (by linarith [log_large h.deep]) (by positivity)
  have h₇ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 250000) hl 4) (sq_nonneg (log (K:ℝ)))
  rw [tolerance,div_mul_eq_mul_div,div_le_iff₀ h₁]
  linarith only [h₆,h₇,h₂,log_six h₀ h₄,h₁]

theorem tolerance_le (h : Width d K) : tolerance K ≤ 1/2 := by
  by_contra! hn
  have h₁ := mul_le_mul_of_nonneg_right hn.le (show 0 ≤ log (d:ℝ) by linarith [log_large h.deep])
  linarith [log_large h.deep,h.tolerance_mul]

theorem boundary_le (h : Width d K) {k b : ℕ} (hk : 1 ≤ k)
    (hr : (b:ℝ) / k ≤ tolerance K) : 2*b ≤ k := by
  have ht := (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp (hr.trans h.tolerance_le)
  exact_mod_cast (by linarith : 2*(b:ℝ) ≤ k)

theorem exponent (h : Width d K) {k b : ℕ} (hk : 1 ≤ k)
    (hr : (b:ℝ) / k ≤ tolerance K) :
    250000 * (1 + b * d * log (d:ℝ)) - (1/23040:ℝ) * d * k ≤ -(d:ℝ)*k/46080 ∧
    -(d:ℝ)*k/46080 ≤ -(d:ℝ)/46080 := by
  have hl : 0 ≤ log (d:ℝ) := by linarith [log_large h.deep]
  have ht := (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp hr
  have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (d:ℝ) * log d by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.tolerance_mul (show 0 ≤ (d:ℝ)*k by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (1:ℝ) ≤ k)
    (show 0 ≤ (d:ℝ) by positivity)
  constructor <;> linarith only [h₁,h₂,h₃,large h.deep]

theorem local_exponent (h : Width d K) {k b : ℕ} (hk : 1 ≤ k)
    (hr : (b:ℝ) / k ≤ tolerance K) :
    250000 * (1 + b * d * log (d:ℝ)) - (1/23040:ℝ) * d * k ≤ -(d:ℝ)/46080 :=
  (h.exponent hk hr).1.trans (h.exponent hk hr).2

theorem record_entropy (h : Width d K) :
    log ((K/8:ℕ):ℝ) ≤ d/184320 ∧
    log ((K/8:ℕ):ℝ) + 3*(K:ℝ)^2 * log 2 ≤ d/92160 := by
  have hk := h.cell_large
  have hr : 0 < ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K/8)
  have hj : ((K/8:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K 8
  have he : 184320 * (K:ℝ) ≤ d := by
    have hk' : (250000:ℝ) ≤ K := by exact_mod_cast hk
    have hs : 9 * (K:ℝ)^2 ≤ d := by exact_mod_cast h.small
    nlinarith
  constructor <;> linarith [log_le_sub_one_of_pos hr,h.entropy]

theorem total_record_cost (h : Width d K) (hv : v ∈ grid N) (hs : side v u) :
    ((records N K v u).card:ℝ) * exp (-(d:ℝ)/46080) ≤ exp (-(d:ℝ)/92160) := by
  have hk := h.eight
  have hr : 0 < ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K/8)
  have hc : ((records N K v u).card:ℝ) ≤ exp ((d:ℝ)/92160) := by
    refine le_trans (Nat.cast_le (α := ℝ) |>.mpr (records_card h.positive hv hs)) ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← log_le_iff_le_exp (by positivity),
      log_mul hr.ne' (by positivity),log_pow]
    push_cast
    exact h.record_entropy.2
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

end Width

def q (d : ℕ) := exp (-(d:ℝ)/9216000)

theorem q_small (h : Width d K) : q d ≤ exp (-49) := by
  rw [q,exp_le_exp]
  linarith [large h.deep]

theorem absorb (h : Width d K) (n : ℕ) :
    15^n * (2^n * (8 * exp (n * (-(d:ℝ)/4608000)))) ≤ 8 * (q d)^n := by
  have he : 30 * exp (-(d:ℝ)/4608000) ≤ q d := by
    have h' : (30:ℝ) ≤ exp 30 := by linarith [add_one_le_exp 30]
    refine (mul_le_mul_of_nonneg_right h' (exp_pos _).le).trans ?_
    rw [←exp_add,q,exp_le_exp]
    linarith [large h.deep]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n)
    (by norm_num))
  rw [exp_nat_mul,show (30:ℝ) = 15 * 2 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end
end Paper.ReviewWhole.Variable
