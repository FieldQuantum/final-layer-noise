import Paper.SharpModel
import Paper.TensorCostBudget

/-!
# Integer precision and window schedule

At requested accuracy ε it suffices to give an integer M with εM ≥ 1.
The time bound is polynomial in n and M. Taking M = ceil(1/ε) gives the
usual polynomial dependence on the reciprocal accuracy. Only the proof of
existence of a depth-dependent integer K uses logarithms of real constants.
-/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset Real FinalLayer
open Paper.Circuit Paper.FinitePrecision Paper.AdaptiveWindow Paper.SharpModel Paper.TensorCost

/-- Bit length of nM, with a one-bit convention at zero. -/
def scale (n M : ℕ) := Nat.log2 (n*M) + 1

def bits (n M : ℕ) := scale n M + 4

def gateBits (L d M : ℕ) := GatePrecision.precision L d (L*L + bits (L*L) M)

/-- Use the full history precisely when the proposed width exceeds L/4. -/
def rows (L K M : ℕ) :=
  let w := K * scale (L*L) M
  if w ≤ L/4 then w else L

theorem scale_pos (n M : ℕ) : 0 < scale n M := Nat.succ_pos _

theorem bits_pos (n M : ℕ) : 0 < bits n M := Nat.succ_pos _

theorem scale_le (n M : ℕ) : scale n M ≤ n*M+1 :=
  Nat.add_le_add_right (Nat.log2_le_self _) _

theorem scale_upper (n M : ℕ) : 2^scale n M ≤ 2*(n*M+1) := by
  rw [scale, pow_succ']
  by_cases h : n*M = 0
  · simp [h]
  · exact Nat.mul_le_mul_left _ ((Nat.log2_self_le h).trans (Nat.le_succ _))

theorem rows_le (L K M : ℕ) : rows L K M ≤ L := by
  unfold rows
  dsimp only
  split <;> omega

theorem rows_bound (L K M : ℕ) : rows L K M ≤ 4*K*scale (L*L) M := by
  rw [Nat.mul_assoc]
  unfold rows
  dsimp only
  split <;> omega

theorem rows_eq (L K M : ℕ) :
    rows L K M = window L (↑(K * scale (L*L) M)) := by
  simp only [rows, window, Nat.ceil_natCast]

variable {n M L K d : ℕ} {C c ε γ : ℝ}

theorem accuracy_scale (hε : 0 < ε) (hM : 1 ≤ ε * M) :
    (n : ℝ) / ε ≤ 2 ^ scale n M := by
  calc
    (n : ℝ) / ε ≤ (n : ℝ) * M := (div_le_iff₀ hε).mpr (by
      linarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) n)])
    _ ≤ _ := by unfold scale; exact_mod_cast (Nat.lt_log2_self (n := n*M)).le

theorem coin_budget (n : ℕ) (hε : 0 < ε) (hM : 1 ≤ ε * M) :
    (n : ℝ) * (8 / (2 : ℝ)^bits n M) ≤ ε/2 := by
  have h := (div_le_iff₀ hε).mp (accuracy_scale (n := n) hε hM)
  rw [bits, pow_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem log_le_scale (hn : 0 < n) (hε : 0 < ε) (hM : 1 ≤ ε * M) :
    log ((n : ℝ) / ε) ≤ scale n M := by
  have hh := log_le_log (by positivity : 0 < (n : ℝ) / ε) (accuracy_scale hε hM)
  rw [log_pow] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))

/-- Only a single positive integer depending on the fixed depth is needed
to generate all windows. -/
def WidthConstant (C c : ℝ) (K : ℕ) : Prop := log (4*C) + 1 ≤ c * K

theorem width_constant (hc : 0 < c) (C : ℝ) : ∃ K : ℕ, 0 < K ∧ WidthConstant C c K := by
  refine ⟨⌈(log (4*C)+1) / c⌉₊ + 1, Nat.succ_pos _, ?_⟩
  unfold WidthConstant
  rw [mul_comm c, ← div_le_iff₀ hc]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem log_width (hC : 1 ≤ C) (hc : 0 < c) (hK : WidthConstant C c K)
    (hn : 0 < n) (hε : 0 < ε) (hM : 1 ≤ ε * M) :
    log (4*C*n/ε) / c ≤ ↑(K * scale n M) := by
  have h : 1 ≤ log (4*C) + 1 := by linarith [log_nonneg (show 1 ≤ 4*C by linarith)]
  have hs : (1 : ℝ) ≤ scale n M := by exact_mod_cast (scale_pos n M)
  rw [mul_div_assoc, log_mul (by linarith) (by positivity), div_le_iff₀ hc, Nat.cast_mul]
  unfold WidthConstant at hK
  linarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (scale n M)),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ log (4*C) by linarith), log_le_scale hn hε hM]

theorem ideal_budget (h : Scale d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hz : log (4*C/ε)/c ≤ ↑(L*L) * γ) :
    retainedError L d (rows L K M) γ ≤ ε/2 := by
  have hn := Nat.mul_pos hL hL
  rw [rows_eq]
  apply (h.adaptive hL hγ hγ' _).trans
  rw [Nat.ceil_natCast]
  exact BandAudit.precision (Nat.cast_pos.mpr hn) h.pos (zero_lt_one.trans_le h.large) hε
    (log_width h.large h.pos hK hn hε hM) hz

/-- Dimension bound of the adaptive clipped strip, including the full-history branch. -/
def dimensionBound (d K n M : ℕ) :=
  4^((d+1)*(2*d+1)) * (2*(n*M+1))^(2*(d+1)*(4*K))

theorem dimension_le (L d K M : ℕ) :
    stripDim L d (rows L K M) ≤ dimensionBound d K (L*L) M := by
  let a := scale (L*L) M
  have hw : min L (rows L K M + 2*d + 1) ≤ (2*d+1) + 4*K*a := by
    have hh : rows L K M ≤ 4*K*a := rows_bound L K M
    omega
  apply (Nat.pow_le_pow_right (show 0 < (4 : ℕ) by decide) (Nat.mul_le_mul_left (d+1) hw)).trans
  rw [Nat.mul_add, pow_add, dimensionBound]
  apply Nat.mul_le_mul_left
  conv_lhs => arg 1; rw [show (4 : ℕ) = 2^2 by decide]
  rw [← pow_mul,
    show 2*((d+1)*(4*K*a)) = a*(2*(d+1)*(4*K)) by ring, pow_mul]
  exact Nat.pow_le_pow_left (scale_upper (L*L) M) _

end Paper.OracleInput
