import Paper.Seeded.ColumnBudget

/-!
# Integral schedule for a binary tolerance request

The implemented parameters take a natural m requesting error at most
1/2^m. Let s be m plus the length of the binary expansion of n = L².
The intermediate tolerance n/2^s is between half the request and the
request. It makes both real logarithms in the analysis exact multiples
of log 2. Choosing the depth coefficient t/log 2 with t integral then
removes all real comparisons, including at the full-history cutoff.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnParameters

open Real Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow Paper.Seeded.ColumnBudget

def windowInt (t L m : ℕ) : ℕ :=
  let w := t * (Nat.log2 (L*L) + 1 + m + 1)
  if w ≤ L/4 then w else L

def bitsInt (L m : ℕ) : ℕ := Nat.log2 (L*L) + 1 + m + 3

/-- Only the analysis uses this real tolerance. -/
noncomputable def tolerance (L m : ℕ) : ℝ :=
  (↑(L*L) : ℝ) / 2^(Nat.log2 (L*L) + 1 + m)

/-- Bridge from the paper's real target to a dyadic request.
The integer algorithm accepts m directly. -/
theorem choose {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ m : ℕ, ε/2 ≤ 1/2^m ∧ 1/2^m ≤ ε := by
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near_of_lt_one he he'
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨k+1, ?_, ?_⟩
  · rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right (by simpa [div_pow] using hu) (by norm_num)
  · simpa [div_pow] using hl.le

private theorem bounds (n m : ℕ) (hn : 0 < n) :
    1 / (2:ℝ)^m / 2 ≤ (n:ℝ) / 2^(n.log2+1+m) ∧
    (n:ℝ) / 2^(n.log2+1+m) ≤ 1 / (2:ℝ)^m := by
  have h₁ : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have h₂ : (n:ℝ) ≤ 2^(n.log2+1) :=
    by exact_mod_cast (Nat.lt_log2_self (n := n)).le
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity),
        pow_add, pow_succ, one_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ 2^m)).trans_eq (by ring)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

private theorem width_log (t n s : ℕ) (hn : 0 < n) :
    ⌈(t : ℝ) / log 2 * log (2*n / ((n:ℝ)/2^s))⌉₊ = t*(s+1) := by
  have h₁ : (n:ℝ) ≠ 0 := by positivity
  have h₂ : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have he : 2*n / ((n:ℝ)/2^s) = 2^(s+1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [he, log_pow, show (t:ℝ)/log 2 * (↑(s+1) * log 2) = ↑(t*(s+1)) by
    rw [Nat.cast_mul]; field_simp; ring, Nat.ceil_natCast]

private theorem bits_log (n s : ℕ) (hn : 0 < n) :
    coinBits n ((n:ℝ) / 2^s / 2) = s+3 := by
  have h₁ : (n:ℝ) ≠ 0 := by positivity
  have h₂ : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have he : 4*n / ((n:ℝ)/2^s/2) = 2^(s+3) := by
    rw [pow_add]
    field_simp
    ring
  rw [coinBits, he, log_pow, mul_div_cancel_right₀ _ h₂, Nat.ceil_natCast]

theorem align (t L m : ℕ) (hL : 2 ≤ L) :
    let δ := tolerance L m
    0 < δ ∧ δ ≤ 1 ∧ 1 / 2^m / 2 ≤ δ ∧ δ ≤ 1 / 2^m ∧
      width (↑t/log 2) L δ = windowInt t L m ∧ bits L δ = bitsInt L m := by
  intro δ
  have hn : 0 < L * L := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hl,hu⟩ := bounds (L*L) m hn
  have h₁ : 1 / (2:ℝ)^m ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  refine ⟨lt_of_lt_of_le (by positivity) hl, hu.trans h₁, hl, hu, ?_, ?_⟩
  · unfold width window δ tolerance windowInt
    rw [width_log t (L*L) _ hn]
  · exact bits_log (L*L) _ hn

end Paper.Seeded.ColumnParameters
