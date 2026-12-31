import Paper.Seeded.ColumnProgram

/-!
# From the actual seed trace to a uniform polynomial

The oracle gives each signed scalar at f fractional bits in at most
A (n+f+1)^r bit steps. Here A,r are arbitrary fixed natural numbers.
Only 32 real components per gate and one noise parameter are needed.
The supplied layers contain the fixed geometry of the physical circuit.
-/
set_option autoImplicit false

namespace Paper.Seeded.ColumnTime
open Real Finset MeasureTheory FinalLayer Paper.Seeded.Circuit Paper.Seeded.FinitePrecision
open Paper.Seeded.ColumnGrowth Paper.Seeded.ColumnPrecision Paper.Seeded.ColumnReadout Paper.Seeded.ColumnOracle
open Paper.Seeded.ColumnParameters Paper.Seeded.ColumnBudget Paper.Seeded.ColumnProgram
open Paper.Seeded.ColumnArithmetic (bitUnits)

variable {L d t m b : ℕ} {ε γ : ℝ} {E : Encoder} {y : ℤ}

/-- The oracle can be omitted for pre-encoded input by setting A to zero. -/
def allowance (A r L d t w b : ℕ) := control L d t b + cost A r L d w b

def inputCalls (G : ColumnInput.Layers L) := 32*G.flatten.length

def queryBill (A r d b : ℕ) (G : ColumnInput.Layers L) :=
  let n := L*L
  let p := precision L d b
  inputCalls G * (A * (n + (p+2) + 1)^r) + A * (n + (b+1) + 1)^r

theorem oracle_bound (A r b : ℕ) (E : Encoder) (U : Gates L d) :
    queryBill A r d b (coded E U) ≤ oracle A r L d b := by
  have hc : inputCalls (coded E U) ≤ components L d :=
    Nat.mul_le_mul_left _ (ColumnPrecision.input_shape E U).2
  unfold queryBill oracle
  dsimp only
  rw [Nat.succ_mul]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Charge actual calls to the input routine, conversion and the measured
execution, with no expectation over any seed array. -/
def time (A r t d m : ℕ) (G : ColumnInput.Layers L) (y : ℤ) (a : Seeds L (bitsInt L m)) :=
  queryBill A r d (bitsInt L m) G + (ColumnProgram.sample t d m G y a).ops

theorem per_seed (A r t m : ℕ) (hE : Accurate (precision L d (bitsInt L m)) E)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hy : |(y:ℝ)/2^(bitsInt L m+1)-γ| ≤ 1/2^(bitsInt L m+1))
    (U : Gates L d) (a : Seeds L (bitsInt L m)) :
    time A r t d m (coded E U) y a ≤
      allowance A r L d t (windowInt t L m) (bitsInt L m) := by
  have h := (execute_spec hE hg hg' hy U (windowInt t L m) a).2
  unfold time allowance cost
  simp only [ColumnProgram.sample]
  apply (Nat.add_le_add (oracle_bound A r _ E U) (Nat.add_le_add_left h _)).trans
  exact le_of_eq (by ac_rfl)

theorem polynomial (d A r : ℕ) (ht : 0 < (t:ℝ)/log 2) :
    Poly (fun L ε => allowance A r L d t (width (t/log 2) L ε) (bits L ε)) := by
  have k := ((((poly_side.mul poly_side).add (poly_const d)).add (poly_const t)).add
      poly_bits).add (poly_const 32)
  have wide := ((poly_const 2).mul k).add (poly_const 4)
  have bit := (poly_const 16).mul ((poly_const 100).mul ((wide.add (poly_const 2)).pow 2))
  exact ((k.add (poly_const 32)).mul bit).add (ColumnBudget.polynomial ht d A r)

/-- Rounding the request to an integer exponent costs at most a factor
four in tolerance. This only changes constants fixed before L and ε. -/
theorem align_rate (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : ε/2 ≤ 1/2^m) (hm' : 1/2^m ≤ ε) (ht : 0 < (t:ℝ)/log 2)
    (hr : 3 * ((t:ℝ)/log 2) * log (2/ε) ≤ ↑(L*L) * γ) :
    let δ := tolerance L m
    ε/4 ≤ δ ∧ δ ≤ ε ∧ (t:ℝ)/log 2 * log (2/δ) ≤ ↑(L*L) * γ := by
  intro δ
  obtain ⟨hδ,_,hl,hu,_⟩ := align t L m hL
  have hd : ε/4 ≤ δ := by unfold δ; linarith
  refine ⟨hd, hu.trans hm', ?_⟩
  have hlog : log (2/δ) ≤ 3*log (2/ε) := by
    have h₂ : log 2 ≤ log (2/ε) :=
      log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
    calc
      _ ≤ log (2/(ε/4)) := log_le_log (by unfold δ; positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd)
      _ = log (2^2) + log (2/ε) := by
        rw [show (2:ℝ)/(ε/4) = 2^2*(2/ε) by ring, log_mul (by norm_num) (by positivity)]
      _ ≤ _ := by rw [log_pow]; norm_num; linarith
  exact ((mul_le_mul_of_nonneg_left hlog ht.le).trans_eq (by ring)).trans hr

theorem scale_rate {C : ℝ} {q : ℕ} (hC : 0 < C) (he : 0 < ε) (hδ : ε/4 ≤ tolerance L m) :
    C * (2 * ↑(L*L) / tolerance L m)^q ≤ (C * 8^q) * (↑(L*L)/ε)^q := by
  rw [mul_assoc C, ← mul_pow]
  have hpos := lt_of_lt_of_le (by positivity : 0 < ε/4) hδ
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) hC.le
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hδ).trans_eq (by ring)

end Paper.Seeded.ColumnTime
