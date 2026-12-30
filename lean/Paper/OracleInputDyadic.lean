import Paper.OracleInput

/-!
# Adapting arbitrary dyadic replies to the integer grid

A reply is a signed integer times a power of one half. Its exponent may
itself be written in binary. The adapter first checks for a tiny operand,
so a short encoding of an enormous exponent never allocates that many
binary digits. Only integer rounding of the supplied rational is used.
-/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.GatePrecision Paper.FinitePrecision

abbrev Dyad := ℤ × ℕ
abbrev RawCode := EdgeSpace → EdgeSpace → Dyad × Dyad
abbrev Raw (L d : ℕ) := Fin (circuitEdges L d).length → RawCode

noncomputable def value (x : Dyad) : ℝ := (x.1 : ℝ) / 2^x.2

def Valid (p : ℕ) (y : ℝ) (x : Dyad) : Prop :=
  |y - value x| ≤ 1 / 2^p

def ValidCode (p : ℕ) (U : Gate EdgeSpace) (z : RawCode) : Prop :=
  ∀ a b, Valid p (U.val a b).re (z a b).1 ∧ Valid p (U.val a b).im (z a b).2

variable {L d p r A : ℕ}

def ValidRaw (p : ℕ) (U : Gates L d) (z : Raw L d) : Prop :=
  ∀ k, ValidCode p (U k) (z k)

/-- Half ties are rounded upward, with Euclidean division also for
negative signed answers. -/
def nearest (p : ℕ) (x : Dyad) : ℤ :=
  (x.1 * 2^(p+1) + 2^x.2) / 2^(x.2+1)

/-- A sufficiently negative exponent is detected by comparing lengths. -/
def cutoff (p : ℕ) (x : Dyad) : ℕ := p + 1 + (x.1.natAbs.log2 + 1)

def quantize (p : ℕ) (x : Dyad) : ℤ :=
  if cutoff p x ≤ x.2 then 0 else nearest p x

def encodeReply (r : ℕ) (z : RawCode) : Code := fun a b =>
  (quantize (r+1) (z a b).1, quantize (r+1) (z a b).2)

def reduce (r : ℕ) (z : Raw L d) : Input L d := fun k => encodeReply r (z k)

private theorem nearest_error (p : ℕ) (x : Dyad) :
    |value x - (nearest p x : ℝ) / 2^p| ≤ 1 / 2^(p+1) := by
  let v := x.1 * 2^(p+1) + 2^x.2
  have hlo : (nearest p x : ℝ) * 2^(x.2+1) ≤ (x.1 : ℝ) * 2^(p+1) + 2^x.2 := by
    have h : nearest p x * 2^(x.2+1) ≤ x.1 * 2^(p+1) + 2^x.2 :=
      Int.ediv_mul_le v (by positivity : (2 : ℤ)^(x.2+1) ≠ 0)
    have hh := (Int.cast_le (R := ℝ)).mpr h
    push_cast at hh
    exact hh
  have hhi : (x.1 : ℝ) * 2^(p+1) + 2^x.2 < ((nearest p x : ℝ) + 1) * 2^(x.2+1) := by
    have h : x.1 * 2^(p+1) + 2^x.2 < (nearest p x + 1) * 2^(x.2+1) :=
      Int.lt_ediv_add_one_mul_self v (by positivity : (0 : ℤ) < 2^(x.2+1))
    have hh := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at hh
    exact hh
  simp only [pow_succ] at hlo hhi
  rw [value, pow_succ, div_sub_div _ _ (by positivity) (by positivity), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2^x.2 * 2^p),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_comm ((2 : ℝ)^p), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show ∀ z : ℝ, |z| * 2 = |z*2| by intro z; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)], abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem tiny (p : ℕ) (x : Dyad) (h : cutoff p x ≤ x.2) :
    |value x| ≤ 1 / 2^(p+1) := by
  have hz : |(x.1 : ℝ)| ≤ 2^(x.1.natAbs.log2 + 1) := by
    rw [← Int.cast_abs, ← Int.cast_natAbs]
    exact_mod_cast (Nat.lt_log2_self (n := x.1.natAbs)).le
  rw [value, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^x.2),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  apply (mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2^(p+1))).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem quantize_error (p : ℕ) (x : Dyad) :
    |value x - (quantize p x : ℝ) / 2^p| ≤ 1 / 2^(p+1) := by
  unfold quantize
  split
  · simpa using tiny p x ‹_›
  · exact nearest_error p x

/-- A single guard bit in the request suffices. -/
theorem Valid.quantized {x : Dyad} {y : ℝ} (h : Valid (p+1) y x) :
    |y - (quantize p x : ℝ) / 2^p| ≤ 1 / 2^p := by
  apply (abs_sub_le y (value x) _).trans
  apply (add_le_add h (quantize_error p x)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

theorem ValidCode.close {U : Gate EdgeSpace} {z : RawCode} (h : ValidCode (r+2) U z) :
    Close r U (encodeReply r z) :=
  close_of_components (fun a b => (h a b).1.quantized) (fun a b => (h a b).2.quantized)

theorem ValidRaw.answers {U : Gates L d} {z : Raw L d} (h : ValidRaw (r+2) U z) :
    Answers U r (reduce r z) := fun k => (h k).close

/-- Binary output-size condition implied by a bit-time bound on the
oracle. Both numerator and exponent are bounded in bit length. -/
def Encoded (A : ℕ) (x : Dyad) : Prop := x.1.natAbs < 2^A ∧ x.2 < 2^A

def EncodedRaw (A : ℕ) (z : Raw L d) : Prop :=
  ∀ k a b, Encoded A (z k a b).1 ∧ Encoded A (z k a b).2

theorem Encoded.limit {x : Dyad} (h : Encoded A x) (p : ℕ) :
    cutoff p x ≤ p + A + 2 := by
  have hlog : x.1.natAbs.log2 ≤ A := by
    by_cases hx : x.1.natAbs = 0
    · simp [hx]
    · exact ((Nat.log2_lt hx).mpr h.1).le
  unfold cutoff
  omega

end Paper.OracleInput
