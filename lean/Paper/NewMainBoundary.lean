import Paper.NewMainCutoff

/-!
# Both admissible expansions at the switch point

The two tests in the high-error construction have a common closed endpoint.
This endpoint admits both answers of the finite digit test. Replacing one of
the bounds by a strict inequality would invalidate one accepted expansion.
-/

set_option autoImplicit false
namespace Paper.NewMain
open Paper.AccuracyInput

variable {k n : ℕ} {b : ℕ → Bool}

private theorem all_ones (h : ∀ i < n, b i = true) : binaryPrefix b n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    rw [binaryPrefix, h n (Nat.lt_succ_self _), Bool.toNat_true, pow_succ]
    omega

private theorem terminal (d : Bool) (hinit : ∀ i, i+1 < k → b i = true)
    (hat : cap k * 2^k = (binaryPrefix b k : ℝ) + d.toNat)
    (htail : ∀ i ≥ k, b i = d) : Represents b (cap k) := by
  intro n
  rcases lt_or_ge n k with hn|hn
  · have h : (binaryPrefix b n : ℝ) + 1 = 2^n := by
      exact_mod_cast all_ones (b := b) (n := n) (fun i hi => hinit i (by omega))
    have hh : (1/(2:ℝ)^k) * 2^n ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ (by norm_num) hn.le
    have hl : 0 ≤ (1/(2:ℝ)^k) * 2^n := by positivity
    rw [cap, sub_mul, one_mul]
    constructor <;> linarith
  · have he : cap k * 2^n = (binaryPrefix b n : ℝ) + d.toNat := by
      induction n, hn using Nat.le_induction with
      | base => exact hat
      | succ n hn ih =>
        rw [pow_succ, ← mul_assoc, ih, binaryPrefix, htail n hn]
        push_cast
        ring
    rw [he]
    cases d <;> simp

/-- The two answers at ε = 1 - 2^(-k) have equal cost and both are valid. -/
theorem cutoff_tie (hk : 0 < k) :
    ∃ b c : ℕ → Bool, Represents b (cap k) ∧ Represents c (cap k) ∧
      «prefix» b k = (true, 8*k+1) ∧ «prefix» c k = (false, 8*k+1) := by
  let b := fun i : ℕ => decide (i < k)
  let c := fun i : ℕ => decide (i+1 ≠ k)
  have hb (i : ℕ) (hi : i < k) : b i = true := decide_eq_true hi
  have hc (i : ℕ) (hi : i+1 < k) : c i = true := decide_eq_true hi.ne
  have eb := all_ones hb
  have ec : binaryPrefix c k + 2 = 2^k := by
    cases k with
    | zero => omega
    | succ j =>
      have h := all_ones (b := c) (n := j) (fun i hi => hc i (by omega))
      rw [binaryPrefix, show c j = false by exact decide_eq_false (not_not.mpr rfl),
        Bool.toNat_false, pow_succ]
      omega
  have hv : cap k * 2^k = (2:ℝ)^k - 1 := by
    rw [cap, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  refine ⟨b,c,terminal false (fun i hi => hb i (by omega)) ?_ ?_,
    terminal true hc ?_ ?_, Prod.ext ?_ (prefix_cost b k), Prod.ext ?_ (prefix_cost c k)⟩
  · have h : (binaryPrefix b k : ℝ) + 1 = 2^k := by exact_mod_cast eb
    rw [hv, Bool.toNat_false, Nat.cast_zero]
    linarith
  · exact fun i hi => decide_eq_false (not_lt.mpr hi)
  · have h : (binaryPrefix c k : ℝ) + 2 = 2^k := by exact_mod_cast ec
    rw [hv, Bool.toNat_true, Nat.cast_one]
    linarith
  · exact fun i hi => decide_eq_true (by omega : i+1 ≠ k)
  · exact (prefix_spec b k).2.mpr eb
  · apply Bool.eq_false_iff.mpr
    intro h
    have hh := (prefix_spec c k).2.mp h
    omega

end Paper.NewMain
