import Paper.EffectService
import Paper.OracleInputLog

/-!
# Scaled accuracy, window size and query lengths

The integer input can be any fixed multiple of the rounded reciprocal
accuracy. This includes the triple multiplier for observable estimation.
The extra digits for spectral preprocessing are independent of n.
-/

set_option autoImplicit false
namespace Paper.EffectSampler.Service
open Real
open Paper.OracleInput (scale bits rows bootWidth randomBits)
open Paper.CyclePrecision (Sufficient inverse_parameter)

variable {n L : ℕ} {γ ε Z : ℝ}

def extra (a : ℕ) := (512*a).log2+1

noncomputable def linearFactor (d a : ℕ) (Z : ℝ) :=
  OracleInput.digitFactor d Z + extra a + 10

theorem scale_scaled (a n m : ℕ) : scale n (512*(a*m)) ≤ scale n m + extra a := by
  have hm : n*(512*(a*m)) = n*m*(512*a) := by ring
  unfold scale extra
  rw [hm]
  by_cases hz : n*m*(512*a) = 0
  · simp only [hz,Nat.log2_zero]
    omega
  have hp := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_log2_self (n := n*m))
    (Nat.lt_log2_self (n := 512*a))
  rw [← pow_add,← Nat.log2_lt hz] at hp
  omega

theorem request_scaled (d a n m : ℕ) :
    request d n (a*m) ≤ OracleInput.request d n m + extra a + 10 := by
  have h := scale_scaled a n m
  unfold request OracleInput.request CycleColumns.precisionAt bits
  omega

theorem request_linear (d a : ℕ) (hZ : 0 < Z) (hn : 1 ≤ n) (he : 0 < ε)
    (he' : ε ≤ 1) (hg : γ ≤ 1) (hr : Sufficient Z n γ ε) :
    request d n (a*⌈1/ε⌉₊) ≤ linearFactor d a Z*n := by
  have h := OracleInput.request_linear d hZ hn he he' hg hr
  apply (request_scaled d a n _).trans
  rw [linearFactor,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add h (Nat.le_mul_of_pos_right _ hn))
    (Nat.le_mul_of_pos_right _ hn)

theorem boot_linear (d K a : ℕ) (hZ : 0 < Z) (hL : 1 ≤ L) (he : 0 < ε)
    (he' : ε ≤ 1) (hg : γ ≤ 1) (hr : Sufficient Z (L*L) γ ε) :
    bootWidth L d K (512*(a*⌈1/ε⌉₊)) ≤ (linearFactor d a Z+d+K+17)*(L*L) := by
  apply (OracleInput.boot_le_request d K hL _).trans
  have hn := Nat.mul_pos hL hL
  have hl : L ≤ L*L := Nat.le_mul_of_pos_right L hL
  have hh := request_linear d a hZ hn he he' hg hr
  have hq : OracleInput.request d (L*L) (512*(a*⌈1/ε⌉₊)) ≤ linearFactor d a Z*(L*L) := by
    unfold request at hh
    unfold OracleInput.request
    omega
  nlinarith [Nat.le_mul_of_pos_right d hn,Nat.le_mul_of_pos_right K hn]

theorem rows_log (hL : 1 ≤ L) (K a : ℕ) (he : 0 < ε) (he' : ε ≤ 1) :
    (rows L K (512*(a*⌈1/ε⌉₊)) : ℝ) ≤
      4*K*(2+log (↑(L*L)/ε)/log 2 + extra a) := by
  obtain ⟨hm,hu⟩ := inverse_parameter he he'
  have hs := OracleInput.scale_log (Nat.mul_pos hL hL) he hm hu
  apply ((Nat.cast_le (α := ℝ)).mpr (OracleInput.rows_bound L K _)).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((Nat.cast_le (α := ℝ)).mpr (scale_scaled a (L*L) _)).trans
  rw [Nat.cast_add]
  exact add_le_add_right hs _

theorem random_linear (a : ℕ) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) :
    (randomBits n (512*(a*⌈1/ε⌉₊)) : ℝ) ≤ 2*n*(6+log ((n:ℝ)/ε)/log 2+extra a) := by
  have hb := OracleInput.bits_log hn he he'
  have hs : bits n (512*(a*⌈1/ε⌉₊)) ≤ bits n ⌈1/ε⌉₊ + extra a := by
    unfold bits
    have := scale_scaled a n ⌈1/ε⌉₊
    omega
  unfold randomBits
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((Nat.cast_le (α := ℝ)).mpr hs).trans
  rw [Nat.cast_add]
  exact add_le_add_right hb _

end Paper.EffectSampler.Service
