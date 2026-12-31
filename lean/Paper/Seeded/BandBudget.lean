import Paper.Seeded.IntegerQuery

/-!
# Theorem 2, window and binary precision at the refined threshold

The main text's running-time paragraph and SM S2 use the same
K log(2/ε) ≤ nγ hypothesis as the error theorem. Here n = L².
The target of the arithmetic estimates is the encoded input and the
integer query of Paper.Seeded.IntegerQuery. A cut assignment count is a
geometric bound. It does not establish a contraction algorithm's runtime.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandBudget

open Finset Real FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.LightCone Paper.Seeded.Strip
open Paper.Seeded.AdaptiveWindow Paper.Seeded.FinitePrecision Paper.Seeded.GatePrecision Paper.Seeded.IntegerQuery
noncomputable section

variable {L n d : ℕ} {K ε γ : ℝ}

/-- Basic scale used in both ceiling estimates. -/
theorem scale_gt_one (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) :
    1 < 2 * (n : ℝ) / ε := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [lt_div_iff₀ he]
  linarith

/-- Logarithmic cost is at most linear in n, even for a varying tolerance. -/
theorem log_bound (hn : 1 ≤ n) (he : 0 < ε) (hK : 0 < K) (hg' : γ ≤ 1)
    (hr : K * log (2/ε) ≤ (n : ℝ) * γ) :
    log (2 * (n : ℝ) / ε) ≤ log n + n / K := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show 2 * (n : ℝ) / ε = n * (2/ε) by ring, log_mul hn'.ne' (by positivity)]
  apply add_le_add_left
  rw [le_div_iff₀ hK, mul_comm]
  exact hr.trans (mul_le_of_le_one_right hn'.le hg')

/-- The ceiling remains positive, and both choices of window are strictly
below four times that ceiling, including at the L/4 boundary. -/
theorem window_strict (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hK : 0 < K) :
    let z := K * log (2 * ↑(L*L) / ε)
    1 ≤ window L z ∧ window L z < 4 * ⌈z⌉₊ := by
  intro z
  have hp : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr
    (mul_pos hK (log_pos (scale_gt_one (show 1 ≤ L*L by nlinarith) he he')))
  unfold window
  split <;> omega

/-- Logarithmic word length for the retained draw and the two independent
readout draws. One use of the random word consumes b bits. -/
theorem coin_bits_log (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) :
    (coinBits n (ε/2) : ℝ) ≤ 3 + log (2 * (n : ℝ) / ε) / log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hs := scale_gt_one hn he he'
  have ht : log (4 * (n : ℝ) / (ε/2)) = 2 * log 2 + log (2 * (n : ℝ) / ε) := by
    rw [show 4 * (n : ℝ) / (ε/2) = 2^2 * (2 * n / ε) by ring,
      log_mul (by norm_num) (by linarith), log_pow]
    norm_num
  unfold coinBits
  rw [ht, add_div, mul_div_cancel_right₀ _ h2.ne']
  exact (Nat.ceil_lt_add_one (by have := log_pos hs; positivity)).le.trans_eq (by ring)

/-- A constant depending only on K for the random word bound. -/
def wordCoeff (K : ℝ) : ℝ := 3 + (1 + 1/K) / log 2

theorem coin_bits_linear (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1)
    (hK : 0 < K) (hg' : γ ≤ 1) (hr : K * log (2/ε) ≤ (n : ℝ) * γ) :
    (coinBits n (ε/2) : ℝ) ≤ wordCoeff K * n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := log_le_sub_one_of_pos (show 0 < (n : ℝ) by linarith)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine (coin_bits_log hn he he').trans ?_
  calc
    _ ≤ 3 * n + ((n : ℝ) + n/K) / log 2 := by
      apply add_le_add (by linarith)
      apply div_le_div_of_nonneg_right _ h2.le
      exact (log_bound hn he hK hg' hr).trans (by linarith)
    _ = wordCoeff K * n := by unfold wordCoeff; ring

/-- Each real and imaginary part in the gate code has p+1 fractional bits,
where p is the precision parameter of the actual integer sampler. -/
theorem gate_fractional_bits (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hK : 0 < K) (hg' : γ ≤ 1) (hr : K * log (2/ε) ≤ ↑(L*L) * γ) (d : ℕ) :
    let n := L*L
    let b := coinBits n (ε/2)
    (↑(precision L d (n + b) + 1) : ℝ) ≤ (4 + 6 * d + wordCoeff K) * n := by
  intro n b
  have hn : 1 ≤ n := by unfold n; nlinarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (b : ℝ) ≤ wordCoeff K * n := coin_bits_linear hn he he' hK hg' hr
  change (↑(n + 1 + 6 * (d * n) + (n + b) + 1) : ℝ) ≤ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem floor_size {x : ℝ} (hx : |x| ≤ 1) (b : ℕ) :
    ⌊x * 2^b⌋.natAbs ≤ 2^b := by
  have hm : -(2 : ℝ)^b ≤ x * 2^b ∧ x * 2^b ≤ 2^b := by
    rw [← abs_le, abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ)^b by positivity)]
    exact mul_le_of_le_one_left (by positivity) hx
  have h₁ : -((2:ℤ)^b) ≤ ⌊x * 2^b⌋ := Int.le_floor.mpr (by exact_mod_cast hm.1)
  have h₂ : ⌊x * 2^b⌋ ≤ (2:ℤ)^b := by exact_mod_cast (Int.floor_le _).trans hm.2
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Int.natCast_natAbs, abs_le]
  exact_mod_cast And.intro h₁ h₂

/-- The floor-encoded components fit the signed range [−2^(p+1),2^(p+1)].
This includes the endpoints of the exact unitary entry range. -/
theorem input_size (U : Gate EdgeSpace) (a b : EdgeSpace) (p : ℕ) :
    let z := encode p U a b
    max z.1.natAbs z.2.natAbs ≤ 2 ^ (p+1) := by
  have hu := unitary_entry_norm_le_one U a b
  exact max_le (floor_size ((Complex.abs_re_le_norm _).trans hu) _)
    (floor_size ((Complex.abs_im_le_norm _).trans hu) _)

/-- Numerical size of an actual integer joint-probability query. The
exponent is at most quadratic in n for fixed d and K. The estimate does
not bound how many operations the query uses. -/
theorem integer_query_size (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hK : 0 < K) (hg' : γ ≤ 1) (hr : K * log (2/ε) ≤ ↑(L*L) * γ)
    (U : Gates L d) (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let n := L*L
    let b := coinBits n (ε/2)
    let B := (2 + 2 * (7 + 6 * (d : ℝ) + wordCoeff K) * d) * (n : ℝ)^2
    numerator (query U (n+b) A i) A i x s ≤ 2 ^ ⌈B⌉₊ := by
  intro n b B
  have hn : 1 ≤ n := by unfold n; nlinarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlen : (gatesOn U A i).length ≤ d * n := by
    have h := (cone_sublist (circuitLayers L d U) (insert i A)).length_le
    rw [circuitLayers_flatten, zipGates, List.length_map, List.length_finRange] at h
    exact h.trans (gate_count L d)
  let p := precision L d (n + b)
  have hp : (p : ℝ) + 1 ≤ (4 + 6 * d + wordCoeff K) * n := by
    simpa only [Nat.cast_add, Nat.cast_one] using gate_fractional_bits hL he he' hK hg' hr d
  have hp' : ↑(p + 4) ≤ (7 + 6 * d + wordCoeff K) * n := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith
  refine (numerator_size (gatesOn U A i) p A i x s).trans
    (Nat.pow_le_pow_right (by decide) ?_)
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hlen)) _).trans ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil B)
  change (↑(n + 1 + 2 * ((p + 4) * (d * n))) : ℝ) ≤ B
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hp' ⊢
  have hq := mul_le_mul_of_nonneg_right hp' (show 0 ≤ (d:ℝ) * n by positivity)
  unfold B
  nlinarith [show (n:ℝ) + 1 ≤ 2 * (n:ℝ)^2 by nlinarith]

/-- With four labels for each copy of a crossing gate, the number of
cut assignments at any column boundary is polynomial in n/ε. -/
theorem cut_assignments (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hK : 0 < K)
    (U : Gates L d) (T : Finset (Site L)) (i : Site L) (c : ℕ) :
    let x := 2 * (↑(L*L) : ℝ) / ε
    let w := window L (K * log x)
    (16 : ℝ) ^ ((wires (queryCone L d U T w i)).filter (crosses c)).length ≤
      exp (log 16 * d * (5 + 2 * d)) * x ^ ⌈log 16 * d * (4 * K)⌉₊ :=
  query_cut_polynomial (by norm_num) hK.le
    (scale_gt_one (show 1 ≤ L*L by nlinarith) he he').le U T i c

end
end Paper.Seeded.BandBudget
