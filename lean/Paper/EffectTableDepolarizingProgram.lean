import Paper.EffectTableDepolarizing
import Paper.EffectProgram

/-!
# Depolarizing readout for the full finite-precision input contract

The basis data and one common noise rate are fixed before the circuit
is sampled. Per-site requests use the same accuracy. The cache cost
allows the rate query to be paid for again at each site.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.CycleCircuit Paper.EffectPrecision Paper.CycleColumns
open Paper.OracleInput (Dyad Valid Encoded EncodedCode ValidCode bits gateBits)
open Paper.CyclePrecision (Raw)

variable {σ : ℕ → Fin 4} {L d A k m : ℕ} {γ : ℝ} {q : Dyad}
  {V : Site L → Gate Qubit} {v : Site L → RawBasis}
  {U : Gates σ L d} {z : Raw σ L d}

abbrev Cache (L : ℕ) := _root_.Vector (RawEffect × ℕ) (L*L)

def cache (A k : ℕ) (q : Dyad) (v : Site L → RawBasis) : Cache L :=
  _root_.Vector.ofFn fun j => read A k q (v (Sampler.rowMajor L j))

def lookup (s : Cache L) (i : Site L) : RawEffect :=
  s[((Sampler.rowMajor L).symm i).val].1

def charge (s : Cache L) : ℕ := ∑ j : Fin (L*L), s[j.val].2

def table (A k : ℕ) (q : Dyad) (v : Site L → RawBasis) :
    EffectSampler.Effects L × ℕ :=
  let s := cache A k q v
  (lookup s,charge s)

/-- The allowance fits both the supplied gate replies and the four
derived effect entries. -/
def allowance (A k : ℕ) : ℕ := A + outputWidth k

def familyBudget (A k n : ℕ) : ℕ := n * budget A k

theorem table_spec (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hg : Valid (request k) γ q) (hv : ∀ i, BasisAnswers (request k) (V i) (v i))
    (eg : Encoded A q) (ev : ∀ i, BasisEncodes A (v i)) :
    (∀ i, RawEffect.Answers k (rotateChannel (depolarizingChannel γ h0 h1) (V i))
      ((table A k q v).1 i)) ∧
    (∀ i, RawEffect.Encodes (outputWidth k) ((table A k q v).1 i)) ∧
    (table A k q v).2 ≤ familyBudget A k (L*L) := by
  have hs (i : Site L) := read_spec h0 h1 hg (hv i) eg (ev i)
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · simpa [table,cache,lookup] using (hs i).1
  · simpa [table,cache,lookup] using (hs i).2.1
  · simp only [table,charge,familyBudget]
    refine (sum_le_sum (g := fun _ => budget A k) ?_).trans (by simp)
    intro j _
    simpa [cache] using (hs (Sampler.rowMajor L j)).2.2

private theorem widen {x : Dyad} {B : ℕ} (h : Encoded A x) (hle : A ≤ B) :
    Encoded B x :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) hle),
    h.2.trans_le (Nat.pow_le_pow_right (by decide) hle)⟩

/-- Gate replies continue to be for the original gates. The only local
readout requests are the rate and the four basis components. -/
theorem supplied (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hg : Valid (request (bits (L*L) (512*m)+1)) γ q)
    (hv : ∀ i, BasisAnswers (request (bits (L*L) (512*m)+1)) (V i) (v i))
    (eg : Encoded A q) (ev : ∀ i, BasisEncodes A (v i))
    (gates : ∀ j, ValidCode (gateBits L d (512*m)+10+2) (U j) (z j))
    (words : ∀ j, EncodedCode A (z j)) :
    EffectSampler.Supplied U
      (fun i => rotateChannel (depolarizingChannel γ h0 h1) (V i))
      (allowance A (bits (L*L) (512*m)+1)) m z
      (table A (bits (L*L) (512*m)+1) q v).1 := by
  obtain ⟨ha,hs,_⟩ := table_spec h0 h1 hg hv eg ev
  refine ⟨gates,?_,ha,?_⟩
  · intro j i t
    exact ⟨widen (words j i t).1 (Nat.le_add_right _ _),
      widen (words j i t).2 (Nat.le_add_right _ _)⟩
  · intro i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs i
    exact ⟨widen h₁ (Nat.le_add_left _ _),widen h₂ (Nat.le_add_left _ _),
      widen h₃ (Nat.le_add_left _ _),widen h₄ (Nat.le_add_left _ _)⟩

open PolynomialIn
variable {α f : ℕ → ℕ → ℕ}

theorem request_polynomial (hf : PolynomialIn f) :
    PolynomialIn (fun n S => request (f n S)) := hf.add (const 5)

theorem allowance_polynomial (ha : PolynomialIn α) (hf : PolynomialIn f) :
    PolynomialIn (fun n S => allowance (α n S) (f n S)) :=
  ha.add (((const 4).mul (hf.add (const 6))).add (const 5))

theorem budget_polynomial (ha : PolynomialIn α) (hf : PolynomialIn f) :
    PolynomialIn (fun n S => budget (α n S) (f n S)) :=
  ((const 5).mul (ha.add (OracleInput.adapt_polynomial ha (hf.add (const 4))))).add
    ((const 131072).mul ((hf.add (const 9)).pow 2))

theorem familyBudget_polynomial (ha : PolynomialIn α) (hf : PolynomialIn f) :
    PolynomialIn (fun n S => familyBudget (α n S) (f n S) n) :=
  sites.mul (budget_polynomial ha hf)

/-- The rate and all four basis components can be requested within the
precision allowance already required for the gate entries. -/
theorem request_le_gate (L d m : ℕ) :
    request (bits (L*L) (512*m)+1) ≤ gateBits L d (512*m)+10+2 := by
  change bits (L*L) (512*m)+1+5 ≤ precisionAt d (L*L) (512*m)+10+2
  unfold precisionAt
  omega

end Paper.EffectTableDepolarizing
