import Paper.ReleaseSparse

/-!
# Signed half ties in the reference implementation

A signed input at p+1 places, to be rounded to p places, needs only
Euclidean division by two. The formula includes negative odd numerators.
It avoids constructing and dividing two large powers of two for every
matrix component of a deep test circuit. The fallback on other dyadics
preserves the general service interface.
-/
set_option autoImplicit false
namespace Paper.ReleaseHalf
open Paper.OracleInput (Dyad cutoff quantize nearest RawCode encodeReply)
open Paper.GatePrecision (Code)

theorem one_extra (p : ℕ) (x : ℤ) :
    quantize p (x,p+1) = (x+1) / 2 := by
  have hn : ¬ cutoff p (x,p+1) ≤ p+1 := by
    simp only [cutoff]
    omega
  rw [quantize, if_neg hn]
  change (x*2^(p+1) + 2^(p+1)) / 2^(p+1+1) = _
  rw [← add_one_mul, pow_succ _ (p+1), mul_comm _ (2:ℤ)]
  exact Int.mul_ediv_mul_of_pos_left _ _ (by positivity)

def rounded (p : ℕ) (x : Dyad) : ℤ :=
  if x.2 = p+1 then (x.1+1)/2 else quantize p x

theorem rounded_eq (p : ℕ) (x : Dyad) : rounded p x = quantize p x := by
  rcases x with ⟨z,r⟩
  by_cases h : r = p+1
  · subst r
    simp only [rounded, if_true, one_extra]
  · simp only [rounded, if_neg h]

def gate (r : ℕ) (z : RawCode) : Code := fun a b =>
  (rounded (r+1) (z a b).1, rounded (r+1) (z a b).2)

theorem gate_eq : gate = encodeReply := by
  funext r z a b
  simp only [gate, rounded_eq, encodeReply]

end Paper.ReleaseHalf
