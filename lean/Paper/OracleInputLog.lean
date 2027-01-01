import Paper.CyclePrecisionAccess

/-!
# Logarithmic windows and linear input precision

After rounding the reciprocal parameter up to an integer, all numerical
requests and public arithmetic widths remain linear in n under either
sufficient rate. This also bounds each individual arithmetic operation
by a polynomial in n alone.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Real Paper.CycleColumns
open Paper.CyclePrecision (Sufficient inverse_parameter)
variable {n L M : ℕ} {γ ε Z : ℝ}

theorem scale_log (hn : 1 ≤ n) (hε : 0 < ε) (hM : 1 ≤ ε*M) (hu : (M:ℝ) ≤ 2/ε) :
    (scale n M : ℝ) ≤ 2 + log ((n:ℝ)/ε)/log 2 := by
  have h0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm : M ≠ 0 := by rintro rfl; norm_num at hM
  have hp : n*M ≠ 0 := Nat.mul_ne_zero (by omega) hm
  have hb : (2:ℝ)^(n*M).log2 ≤ (n:ℝ)*M := by exact_mod_cast Nat.log2_self_le hp
  have h := Real.log_le_log (by positivity) (hb.trans
    (mul_le_mul_of_nonneg_left hu h0.le))
  rw [show (n:ℝ)*(2/ε) = 2*(n/ε) by ring,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  rw [scale,Nat.cast_add,Nat.cast_one,← sub_le_iff_le_add',le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem bits_log (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (bits n ⌈1/ε⌉₊ : ℝ) ≤ 6 + log ((n:ℝ)/ε)/log 2 := by
  obtain ⟨hM,hu⟩ := inverse_parameter hε hε'
  have h := scale_log hn hε hM hu
  rw [bits,Nat.cast_add]
  push_cast
  linarith

theorem rows_log (hL : 1 ≤ L) (K : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (rows L K ⌈1/ε⌉₊ : ℝ) ≤ 4*K*(2 + log (↑(L*L)/ε)/log 2) := by
  obtain ⟨hM,hu⟩ := inverse_parameter hε hε'
  have h := scale_log (Nat.mul_pos hL hL) hε hM hu
  apply ((Nat.cast_le (α := ℝ)).mpr (rows_bound L K _)).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem request_log (d : ℕ) (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (request d n ⌈1/ε⌉₊ : ℝ) ≤ (6*d+2)*n + 9 + log ((n:ℝ)/ε)/log 2 := by
  unfold request precisionAt
  push_cast
  linarith [bits_log hn hε hε']

theorem log_linear (hZ : 0 < Z) (hn : 1 ≤ n) (hε : 0 < ε) (hγ : γ ≤ 1)
    (hr : Sufficient Z n γ ε) :
    log ((n:ℝ)/ε) ≤ n + n/Z := by
  have h0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h := mul_le_of_le_one_right h0.le hγ
  rcases hr with hr|hr
  · rw [mul_comm Z] at hr
    have hl := (le_div_iff₀ hZ).mpr (hr.trans h)
    rw [Real.log_div (by norm_num) hε.ne'] at hl
    rw [Real.log_div h0.ne' hε.ne']
    linarith [Real.log_le_sub_one_of_pos h0,Real.log_pos (by norm_num : (1:ℝ)<2)]
  · have ht := (div_le_iff₀ h0).mp hr
    rw [mul_comm γ, mul_comm Z] at ht
    exact ((le_div_iff₀ hZ).mpr (ht.trans h)).trans (le_add_of_nonneg_left h0.le)

/-- Sufficient linear coefficient for each input request. -/
noncomputable def digitFactor (d : ℕ) (Z : ℝ) : ℕ :=
  ⌈(6:ℝ)*d + 11 + (1+1/Z)/log 2⌉₊

theorem request_linear (d : ℕ) (hZ : 0 < Z) (hn : 1 ≤ n) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hγ : γ ≤ 1) (hr : Sufficient Z n γ ε) :
    request d n ⌈1/ε⌉₊ ≤ digitFactor d Z * n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply (request_log d hn hε hε').trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.le_ceil ((6:ℝ)*d + 11 + (1+1/Z)/log 2)) (Nat.cast_nonneg n))
  have h := div_le_div_of_nonneg_right (log_linear hZ hn hε hγ hr)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem boot_le_request (d K : ℕ) (hL : 1 ≤ L) (M : ℕ) :
    bootWidth L d K M ≤ L+d+K + request d (L*L) M + 16 := by
  have hm : M.log2 ≤ (L*L*M).log2 := by
    by_cases h : M = 0
    · simp [h]
    have hh := Nat.le_mul_of_pos_left M (Nat.mul_pos hL hL)
    exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (hh.trans_lt Nat.lt_log2_self))
  simp only [bootWidth,(frame_spec _).1,request,precisionAt,bits,scale]
  omega

theorem boot_linear (d K : ℕ) (hZ : 0 < Z) (hL : 1 ≤ L) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hγ : γ ≤ 1) (hr : Sufficient Z (L*L) γ ε) :
    bootWidth L d K ⌈1/ε⌉₊ ≤ (digitFactor d Z + d + K + 17) * (L*L) := by
  apply (boot_le_request d K hL _).trans
  have h := request_linear d hZ (Nat.mul_pos hL hL) hε hε' hγ hr
  nlinarith [Nat.mul_pos hL hL]

theorem random_log (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (randomBits n ⌈1/ε⌉₊ : ℝ) ≤ 2 * n * (6 + log ((n:ℝ)/ε)/log 2) := by
  unfold randomBits
  push_cast
  exact mul_le_mul_of_nonneg_left (bits_log hn hε hε') (by positivity)

theorem random_quadratic (hZ : 0 < Z) (hn : 1 ≤ n) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hγ : γ ≤ 1) (hr : Sufficient Z n γ ε) :
    randomBits n ⌈1/ε⌉₊ ≤ 2 * digitFactor 0 Z * n^2 := by
  have h := (noise_request 0 n ⌈1/ε⌉₊).trans (request_linear 0 hZ hn hε hε' hγ hr)
  unfold randomBits
  apply (Nat.mul_le_mul_left (2*n) (show bits n ⌈1/ε⌉₊ ≤ digitFactor 0 Z * n by omega)).trans
  exact le_of_eq (by ring)

end Paper.OracleInput
