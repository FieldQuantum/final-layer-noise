import Paper.EffectProgram

/-!
# Bit complexity of the product-effect program

Charge one service call per queried component, including its encoded
length. The bound is uniform in matching order, replies and random words.
-/
set_option autoImplicit false
namespace Paper.EffectSampler
open Real Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.Heterogeneous
open Paper.EffectPrecision Paper.CycleCircuit
open Paper.ReadoutSeeds (Seed Table)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (Label)
open Paper.OracleInput (bits gateBits rows)

open MeasureTheory
open Paper.CyclePrecision (Ensemble Raw Input Answers)
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.OracleInput (WidthConstant)
variable {σ : ℕ → Fin 4} {L d b w r K m A : ℕ} {H : Site L → Code}
  {M : Site L → QubitChannel} {U : Gates σ L d} {ε C c : ℝ}
open Paper.OracleInput (setupBudget replyCost replyBudget adaptCost adapt_polynomial)
open Paper.CycleColumns (PolynomialIn precisionAt precision_polynomial)
open Paper.EffectTableSampler (scale_polynomial)

def request (d n m : ℕ) : ℕ := precisionAt d n (512*m)+10+2
def allowance (d T j n m : ℕ) : ℕ := T*(n + request d n m + 1)^j

theorem allowance_mono {d T j n m p : ℕ} (hp : p ≤ request d n m) :
    T*(n + p + 1)^j ≤ allowance d T j n m := by
  unfold allowance
  gcongr

theorem effect_request (d n m : ℕ) : bits n (512*m)+1 ≤ request d n m := by
  unfold request precisionAt
  omega

def assemblyBudget (d K A n m : ℕ) : ℕ :=
  (replyBudget A (precisionAt d n (512*m)+10) d n + n*RawEffect.budget A (bits n (512*m))) +
    EffectTableSampler.costAt d K n m

def budget (d K A n m : ℕ) : ℕ :=
  setupBudget d K A n (512*m) +
    (assemblyBudget d K A n m + EffectOne.budget A (bits n (512*m)))

variable {z : Raw σ L d} {a : Effects L}

theorem read_charge (h : Supplied U M A m z a) :
    (∑ i, (RawEffect.read A (bits (L*L) (512*m)) (a i)).2) ≤
       L*L*RawEffect.budget A (bits (L*L) (512*m)) := by
  apply (sum_le_sum (s := univ) (fun i _ => (RawEffect.read_spec (h.sizes i) _).2)).trans_eq
  simp [Site]

theorem assembly_cost (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (h : Supplied U M A m z a) (K : ℕ) (s : Tape L m) :
    (assembly A K m z a s).2 ≤ assemblyBudget d K A (L*L) m :=
  Nat.add_le_add (Nat.add_le_add
      (OracleInput.replyCost_le h.words (CyclePrecision.input_count σ L d) _) (read_charge h))
    (EffectTableSampler.sample_costAt hσ hL hd h.valid h.answers K s)

theorem program_cost (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d)
    (h : Supplied U M A m z a) (K : ℕ) (s : Tape L m) :
    (program A K m z a s).2 ≤ budget d K A (L*L) m := by
  by_cases hh : L = 1
  · subst L
    simp only [program,dif_pos rfl,singleton]
    exact Nat.add_le_add le_rfl ((EffectOne.machine_cost h.sizes h.effects s).trans
      (Nat.le_add_left _ _))
  · simp only [program,dif_neg hh]
    exact Nat.add_le_add le_rfl ((assembly_cost hσ (by omega) hd h K s).trans
      (Nat.le_add_right _ _))

open Paper.CycleColumns.PolynomialIn

theorem bits_polynomial : PolynomialIn (fun n m => bits n (512*m)) :=
  scale_polynomial bitLength 512

theorem requests (d : ℕ) : PolynomialIn (request d) :=
  ((scale_polynomial (precision_polynomial d) 512).add (const 10)).add (const 2)

theorem allowance_polynomial (d T j : ℕ) : PolynomialIn (allowance d T j) :=
  (const T).mul (((sites.add (requests d)).add (const 1)).pow j)

variable {α : ℕ → ℕ → ℕ}

theorem assembly_polynomial (d K : ℕ) (hα : PolynomialIn α) :
    PolynomialIn (fun n m => assemblyBudget d K (α n m) n m) := by
  have hg := scale_polynomial (precision_polynomial d) 512
  have ha := hα.add (adapt_polynomial hα ((hg.add (const 10)).add (const 1)))
  have he := (const 4).mul (hα.add (adapt_polynomial hα bits_polynomial))
  exact (((((const 16).mul (const d)).mul sites).mul (ha.add ha)).add
    (sites.mul he)).add (EffectTableSampler.cost_polynomial d K)

theorem budget_polynomial (d K : ℕ) (hα : PolynomialIn α) :
    PolynomialIn (fun n m => budget d K (α n m) n m) := by
  have hs : PolynomialIn OracleInput.scale :=
    ((sites.mul accuracy).add (const 1)).mono OracleInput.scale_le
  have hw : PolynomialIn (fun n m => OracleInput.setupWidth d K (α n m) n (512*m)) :=
    ((((((((sites.add (const d)).add (const K)).add ((const 512).mul accuracy)).add hα).add
      (sites.mul ((const 512).mul accuracy))).add ((const K).mul (scale_polynomial hs 512))).add
      (scale_polynomial (precision_polynomial d) 512)).add (const 16))
  exact ((const 64).mul ((const 16384).mul ((hw.add (const 1)).pow 2))).add
    ((assembly_polynomial d K hα).add (EffectOne.budget_polynomial hα bits_polynomial))

theorem uniform_cost (d K : ℕ) (hd : 4 ≤ d) (hα : PolynomialIn α) :
    ∃ B j : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L m : ℕ), 1 ≤ L →
      ∀ (U : Gates σ L d) (M : Site L → QubitChannel) (z : Raw σ L d) (a : Effects L),
      Supplied U M (α (L*L) m) m z a → ∀ s : Tape L m,
      (program (α (L*L) m) K m z a s).2 ≤ B*(L*L + m + 1)^j := by
  obtain ⟨B,j,h⟩ := budget_polynomial d K hα
  exact ⟨B,j,fun _ hσ _ _ hL _ _ _ _ hu s => (program_cost hσ hL hd hu K s).trans (h _ _)⟩

end Paper.EffectSampler
