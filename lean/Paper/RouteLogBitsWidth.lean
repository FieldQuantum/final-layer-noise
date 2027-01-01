import Paper.RouteLogBits
import Paper.OracleInputLog

/-!
# Two-sided grid and tape bounds for SM S2 and S7

The lower bounds refer to the lengths chosen by the particular integer
schedule. They make no minimality assertion about other sampling algorithms.
An integer reciprocal between 1/ε and 2/ε suffices. This includes a
rounded reciprocal and the first nonzero digit of an accuracy stream.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
open Real Paper.Circuit Paper.OracleInput

variable {n m k L : ℕ} {ε : ℝ}

/-- Even if n m is an exact power of two, the lower comparison is strict. -/
theorem grid_size (hn : 0 < n) (hm : 0 < m) :
    16*(n*m) < 2^bits n m ∧ 2^bits n m ≤ 32*(n*m) := by
  have hlo := Nat.log2_self_le (Nat.mul_pos hn hm).ne'
  have hhi := Nat.lt_log2_self (n := n*m)
  rw [bits,scale,pow_add,pow_succ]
  rw [pow_succ] at hhi
  norm_num
  omega

/-- Every additional binary digit in the accuracy parameter contributes
exactly one further random digit in each local word. -/
theorem scaled_bits (hn : 0 < n) (hm : 0 < m) (k : ℕ) :
    bits n (2^k*m) = bits n m + k := by
  have hx : n*m*2^k ≠ 0 := by positivity
  have hl : (n*m).log2+k ≤ (n*m*2^k).log2 := by
    rw [Nat.le_log2 hx,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.mul_pos hn hm).ne')
  have hu : (n*m*2^k).log2 < (n*m).log2+k+1 := by
    rw [Nat.log2_lt hx,show (n*m).log2+k+1 = (n*m).log2+1+k by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)
  unfold bits scale
  rw [show n*(2^k*m) = n*m*2^k by ring]
  omega

theorem effect_bits (hn : 0 < n) (hm : 0 < m) :
    bits n (512*m) = bits n m + 9 := scaled_bits hn hm 9

/-- The exact additional length of the two tapes for the S7 program. -/
theorem effect_tape (hn : 0 < n) (hm : 0 < m) :
    randomBits n (512*m) = randomBits n m + 18*n := by
  rw [randomBits,randomBits,effect_bits hn hm]
  ring

private theorem positive_reciprocal (hl : 1 ≤ ε*m) : 0 < m := by
  by_contra! h
  have hm : m = 0 := by omega
  norm_num [hm] at hl

theorem grid_step (hn : 0 < n) (he : 0 < ε) (hl : 1 ≤ ε*m) (hu : (m:ℝ) ≤ 2/ε) :
    ε/(64*n) ≤ 1/(2:ℝ)^bits n m ∧ 1/(2:ℝ)^bits n m < ε/(16*n) := by
  obtain ⟨h₁,h₂⟩ := grid_size hn (positive_reciprocal hl)
  have hlo : (16:ℝ)*(n*m) < 2^bits n m := by exact_mod_cast h₁
  have hhi : (2:ℝ)^bits n m ≤ 32*(n*m) := by exact_mod_cast h₂
  rw [le_div_iff₀ he] at hu
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hhi he.le,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [mul_lt_mul_of_pos_left hlo he,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

theorem length_interval (hn : 0 < n) (he : 0 < ε) (hl : 1 ≤ ε*m) (hu : (m:ℝ) ≤ 2/ε) :
    4 + log ((n:ℝ)/ε)/log 2 < bits n m ∧
      (bits n m:ℝ) ≤ 6 + log ((n:ℝ)/ε)/log 2 := by
  have hs : (n:ℝ)/ε < (2:ℝ)^scale n m := by
    refine lt_of_le_of_lt (b := (n:ℝ)*m) ((div_le_iff₀ he).mpr ?_) ?_
    · linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
    · unfold scale
      exact_mod_cast (Nat.lt_log2_self (n := n*m))
  have hlog := Real.log_lt_log (by positivity) hs
  rw [Real.log_pow] at hlog
  have hlo := (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hlog
  have hhi := scale_log hn he hl hu
  unfold bits
  push_cast
  constructor <;> linarith

/-- The two complete words reserved at every site obey a pure logarithmic
bound once n/ε ≥ 2. The interval theorem also covers n = 1 and ε close to one. -/
theorem bits_per_site (hn : 0 < n) (he : 0 < ε) (hl : 1 ≤ ε*m) (hu : (m:ℝ) ≤ 2/ε)
    (hlarge : 2 ≤ (n:ℝ)/ε) :
    2*(bits n m:ℝ) ≤ 14*(log ((n:ℝ)/ε)/log 2) ∧
    2*(bits n (512*m):ℝ) ≤ 32*(log ((n:ℝ)/ε)/log 2) := by
  have hk : 1 ≤ log ((n:ℝ)/ε)/log 2 :=
    (one_le_div (Real.log_pos (by norm_num))).mpr (Real.log_le_log (by norm_num) hlarge)
  have h := (length_interval hn he hl hu).2
  rw [effect_bits hn (positive_reciprocal hl)]
  push_cast
  constructor <;> linarith

/-- The actual padded Boolean tapes in both programs, with the reciprocal
chosen as in the article. No depth-dependent constant is needed here. -/
theorem sampler_tapes (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) :
    let n := L*L
    let M := ⌈1/ε⌉₊
    let b := bits n M
    let c := bits n (512*M)
    Fintype.card (Tape L b) = 2^(n*(2*b)) ∧
    Fintype.card (Tape L c) = 2^(n*(2*c)) ∧ c = b + 9 ∧
    2*(b:ℝ) ≤ 14*(log ((n:ℝ)/ε)/log 2) ∧
    2*(c:ℝ) ≤ 32*(log ((n:ℝ)/ε)/log 2) := by
  intro n M b c
  obtain ⟨hl,hu⟩ := CyclePrecision.inverse_parameter he he'
  have hn : 2 ≤ n := by unfold n; nlinarith
  have hp : 0 < n := by omega
  have hlarge : 2 ≤ (n:ℝ)/ε := (le_div_iff₀ he).mpr
    (by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn])
  refine ⟨?_,?_,effect_bits hp (positive_reciprocal hl),bits_per_site hp he hl hu hlarge⟩
  · rw [pack_card,show 2*(L*L)*b = n*(2*b) by unfold n; ring]
  · rw [pack_card,show 2*(L*L)*c = n*(2*c) by unfold n; ring]

end Paper.RouteLogBits
