import Paper.EffectTableDepolarizingProgram
import Paper.EffectCost

/-!
# Product-basis sampler with only depolarizing, basis and gate inputs

One preprocessing pass constructs all measurement words, then invokes
the same product-effect sampler. The first pass does not inspect the
gate replies or the seed. Both passes are counted in the bit budget.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.CycleCircuit Paper.EffectPrecision Paper.CycleColumns
open Paper.OracleInput (Dyad Valid Encoded EncodedCode ValidCode bits gateBits)
open Paper.CyclePrecision (Raw)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (Tape)

variable {σ : ℕ → Fin 4} {L d A m : ℕ} {γ : ℝ} {q : Dyad}
  {V : Site L → Gate Qubit} {v : Site L → RawBasis}
  {U : Gates σ L d} {z : Raw σ L d}

def precision (n m : ℕ) := bits n (512*m)+1

/-- The same length and service bound is used for all supplied words. -/
structure Supplied (U : Gates σ L d) (γ : ℝ) (V : Site L → Gate Qubit) (A m : ℕ)
    (z : Raw σ L d) (q : Dyad) (v : Site L → RawBasis) : Prop where
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  gates : ∀ j, ValidCode (gateBits L d (512*m)+10+2) (U j) (z j)
  words : ∀ j, EncodedCode A (z j)
  rate : Valid (request (precision (L*L) m)) γ q
  basis : ∀ i, BasisAnswers (request (precision (L*L) m)) (V i) (v i)
  rate_size : Encoded A q
  basis_size : ∀ i, BasisEncodes A (v i)

theorem Supplied.supplied (h : Supplied U γ V A m z q v) :
    EffectSampler.Supplied U
      (fun i => rotateChannel (depolarizingChannel γ h.nonneg h.le_one) (V i))
      (allowance A (precision (L*L) m)) m z (table A (precision (L*L) m) q v).1 :=
  Paper.EffectTableDepolarizing.supplied h.nonneg h.le_one h.rate h.basis
    h.rate_size h.basis_size h.gates h.words

theorem Supplied.table_cost (h : Supplied U γ V A m z q v) :
    (table A (precision (L*L) m) q v).2 ≤ familyBudget A (precision (L*L) m) (L*L) :=
  (table_spec h.nonneg h.le_one h.rate h.basis h.rate_size h.basis_size).2.2

def program (A K m : ℕ) (z : Raw σ L d) (q : Dyad)
    (v : Site L → RawBasis) (s : Tape L m) : (Site L → Bool) × ℕ :=
  let p := precision (L*L) m
  let x := table A p q v
  let y := EffectSampler.program (allowance A p) K m z x.1 s
  (y.1,x.2+y.2)

def totalBudget (d K A n m : ℕ) : ℕ :=
  let p := precision n m
  familyBudget A p n + EffectSampler.budget d K (allowance A p) n m

theorem program_eq (A K m : ℕ) (z : Raw σ L d) (q : Dyad)
    (v : Site L → RawBasis) (s : Tape L m) :
    (program A K m z q v s).1 =
      (EffectSampler.program (allowance A (precision (L*L) m)) K m z
        (table A (precision (L*L) m) q v).1 s).1 := rfl

theorem program_law (A K m : ℕ) (z : Raw σ L d) (q : Dyad) (v : Site L → RawBasis) :
    LabelWords.empirical (fun s : Tape L m => (program A K m z q v s).1) =
      EffectSampler.law (allowance A (precision (L*L) m)) K m z
        (table A (precision (L*L) m) q v).1 := rfl

theorem program_cost (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d)
    (h : Supplied U γ V A m z q v) (K : ℕ) (s : Tape L m) :
    (program A K m z q v s).2 ≤ totalBudget d K A (L*L) m :=
  Nat.add_le_add h.table_cost (EffectSampler.program_cost hσ hL hd h.supplied K s)

theorem precision_polynomial : PolynomialIn precision :=
  EffectSampler.bits_polynomial.add (PolynomialIn.const 1)

theorem totalBudget_polynomial (d K : ℕ) {α : ℕ → ℕ → ℕ} (hα : PolynomialIn α) :
    PolynomialIn (fun n m => totalBudget d K (α n m) n m) :=
  (familyBudget_polynomial hα precision_polynomial).add
    (EffectSampler.budget_polynomial d K (allowance_polynomial hα precision_polynomial))

theorem uniform_cost (d K : ℕ) (hd : 4 ≤ d) {α : ℕ → ℕ → ℕ} (hα : PolynomialIn α) :
    ∃ B j : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L m : ℕ), 1 ≤ L →
      ∀ (U : Gates σ L d) (γ : ℝ) (V : Site L → Gate Qubit) (z : Raw σ L d)
        (q : Dyad) (v : Site L → RawBasis),
      Supplied U γ V (α (L*L) m) m z q v → ∀ s : Tape L m,
      (program (α (L*L) m) K m z q v s).2 ≤ B*(L*L+m+1)^j := by
  obtain ⟨B,j,h⟩ := totalBudget_polynomial d K hα
  exact ⟨B,j,fun _ hσ _ _ hL _ _ _ _ _ _ hu s =>
    (program_cost hσ hL hd hu K s).trans (h _ _)⟩

end Paper.EffectTableDepolarizing
