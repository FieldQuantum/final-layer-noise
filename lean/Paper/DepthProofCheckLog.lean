import Paper.DepthProofPrecision
import Paper.DepthNumbers

/-!
# Logarithmic certificates used in the supplementary finite checks

The same 25 odd terms and nonnegative tail enclose each reduced
logarithm. A supplied binary shift is checked for each argument, including
the costs of the ten stopping intervals and the record and shell estimates.
-/
set_option autoImplicit false
namespace Paper.DepthProof.Precision
open Real Paper.DepthNumbers
noncomputable section

def reduced (u : ℚ) (n : ℕ) : Prop := 1 ≤ u/2^n ∧ u/2^n < 2

instance (u : ℚ) (n : ℕ) : Decidable (reduced u n) := by unfold reduced; infer_instance

def logLo (u : ℚ) (n : ℕ) := series (u/2^n) + n*series 2
def logHi (u : ℚ) (n : ℕ) := upper (u/2^n) + n*upper 2

theorem log_bracket {u : ℚ} {n : ℕ} (h : reduced u n) :
    (logLo u n:ℝ) ≤ log u ∧ log u ≤ (logHi u n:ℝ) := by
  have hu : 0 < u := by
    have h' := (one_le_div (by positivity : (0:ℚ) < 2^n)).mp h.1
    exact lt_of_lt_of_le (by positivity) h'
  obtain ⟨hl,hr⟩ := series_bounds h.1
  obtain ⟨hl₂,hr₂⟩ := series_bounds (t := 2) (by norm_num)
  have he : log u = log ((u/2^n : ℚ):ℝ) + n * log ((2:ℚ):ℝ) := by
    push_cast
    rw [log_div (by positivity) (by positivity),log_pow,sub_add_cancel]
  rw [he]
  simp only [logLo,logHi,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact ⟨add_le_add hl (mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg _)),
    add_le_add hr (mul_le_mul_of_nonneg_left hr₂ (Nat.cast_nonneg _))⟩

theorem tilt_log_checks :
    let q := (1+expHi (4*κ))/2
    reduced (5/4) 0 ∧ reduced (4/3) 0 ∧ reduced (1/q) 0 ∧
      912/10^7 < logLo (5/4) 0 - 4*κ + logLo (1/q) 0/2 ∧
      2*κ < logLo (5/4) 0 ∧ logHi (4/3) 0 + κ < 361/1000 ∧
      logHi (4/3) 0 + κ + κ*κ/2 < 364/1000 := by decide +kernel

theorem shell_log_checks :
    let K := (140*1321:ℚ)
    let y := (284/10^6:ℚ)
    reduced (18*K) 21 ∧ reduced (5*K^3) 54 ∧ reduced 15 3 ∧ reduced 6000 12 ∧
      4*upper 2 < 3/1000*1320 ∧ logHi (18*K) 21 + 1 < 25/1000*1320 ∧
      logHi (5*K^3) 54 < 50 ∧ 5361080744/10^8 <
        (15/16-upper 2)*6000 - 5*2200/8 - (logHi 15 3 + 4*logHi 6000 12) ∧
      64^4 * 2 * expHi (25/2)^4 < y^4 ∧ y^2 < 1/2 ∧
      9*y*(1+y)/(1-y)^3 < 3/1000 ∧ 3/1000 < (25-upper 2/2)/12 := by decide +kernel

def nextEndpoint : Band → ℚ
  | .b1 => (table .b2).a
  | .b2 => (table .b3).a
  | .b3 => (table .b4).a
  | .b4 => (table .b5).a
  | .b5 => (table .b6).a
  | .b6 => (table .b7).a
  | .b7 => (table .b8).a
  | .b8 => (table .b9).a
  | .b9 => (table .b10).a
  | .b10 => 487872000

def binaryShift : Band → ℕ
  | .b1 | .b2 | .b3 => 0
  | .b4 | .b5 => 1
  | _ => 2

theorem rates_reduced (b : Band) :
    reduced (nextEndpoint b/(table b).a) (binaryShift b) := by
  cases b <;> decide +kernel

def stoppingStep (b : Band) : ℚ :=
  let r := table b
  let u := nextEndpoint b
  let m : ℚ := if r.a < 4000000 then 2 else 1
  m * (logHi (u/r.a) (binaryShift b) + (u-r.a)/(2*(1320-3)^2)) / r.p

def stoppingSum : ℚ :=
  stoppingStep .b1 + stoppingStep .b2 + stoppingStep .b3 + stoppingStep .b4 +
    stoppingStep .b5 + stoppingStep .b6 + stoppingStep .b7 + stoppingStep .b8 +
    stoppingStep .b9 + stoppingStep .b10

theorem stopping_log_checks :
    let init := (2*6000+6+10000+10^8/(4*(1320-3)^2):ℚ)/1320
    let corners := (4*(49/100)*140*1321:ℚ)/(3*4000000)
    stoppingSum < 48252/1000 ∧ (8/(32/100):ℚ) < 48252/1000 ∧
      init < 16683/1000 ∧ corners < 31/1000 ∧
      init + stoppingSum + corners < 6497/100 ∧ (6497/100:ℚ) < 49/100*140 := by
  decide +kernel

end
end Paper.DepthProof.Precision
