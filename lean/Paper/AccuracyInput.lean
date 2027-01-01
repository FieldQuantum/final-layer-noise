import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Paper.TensorCostBit

/-!
# Access to the error tolerance in the bit model

A number in (0,1] can be given as a binary fractional stream. The first
nonzero digit determines a power-of-two reciprocal target within a factor
of two. Both expansions of a dyadic rational are accepted. Reading the
target needs neither a real logarithm nor an exact comparison to a dyadic
boundary. In particular the program never asks for the final digit.
-/
set_option autoImplicit false
namespace Paper.AccuracyInput
open Real

def binaryPrefix (digits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binaryPrefix digits n + (digits n).toNat

/-- Every prefix has the accepted value in the corresponding closed binary interval. -/
def Represents (digits : ℕ → Bool) (ε : ℝ) : Prop :=
  ∀ n : ℕ, (binaryPrefix digits n : ℝ) ≤ ε * 2^n ∧ ε * 2^n ≤ (binaryPrefix digits n : ℝ) + 1

noncomputable section

private def residual (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | n+1 => let a := 2 * residual ε n
           if 1 ≤ a then a-1 else a

private def expansion (ε : ℝ) (n : ℕ) : Bool := decide (1 ≤ 2 * residual ε n)

private theorem invariant {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (n : ℕ) :
    0 ≤ residual ε n ∧ residual ε n ≤ 1 ∧
      ε * 2 ^ n = (binaryPrefix (expansion ε) n : ℝ) + residual ε n := by
  induction n with
  | zero => simp [residual, binaryPrefix, h₀, h₁]
  | succ n h =>
    simp only [binaryPrefix, expansion, residual, pow_succ]
    by_cases t : 1 ≤ 2 * residual ε n
    · simp only [if_pos t, decide_eq_true t, Bool.toNat_true, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [if_neg t, decide_eq_false t, Bool.toNat_false, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩

theorem representable {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    ∃ b : ℕ → Bool, Represents b ε := by
  refine ⟨expansion ε, fun n => ?_⟩
  obtain ⟨lo, hi, eq⟩ := invariant h₀ h₁ n
  rw [eq]
  exact ⟨le_add_of_nonneg_right lo, add_le_add_left hi _⟩

end

variable {b : ℕ → Bool} {ε : ℝ} {n : ℕ}

theorem zero_binaryPrefix (h : ∀ i < n, b i ≠ true) : binaryPrefix b n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : b n = false := Bool.eq_false_iff.mpr (h n (by omega))
    simp [binaryPrefix, ih (fun i hi => h i (by omega)), e]

theorem first_exists (h : Represents b ε) (he : 0 < ε) : ∃ i, b i = true := by
  by_contra h'
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / ε)
  have hpow : (m:ℝ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  have hg := (div_lt_iff₀ he).mp (hm.trans hpow)
  have hup := (h m).2
  rw [zero_binaryPrefix (fun i _ e => h' ⟨i,e⟩), Nat.cast_zero] at hup
  linarith

theorem leading (h : Represents b ε) (hx : b n = true) (h0 : ∀ i < n, b i ≠ true) :
    1 ≤ ε * 2^(n+1) ∧ ε * 2^(n+1) ≤ 2 := by
  have ht := h (n+1)
  rw [binaryPrefix,zero_binaryPrefix h0,hx] at ht
  norm_num at ht
  exact ht

end Paper.AccuracyInput
