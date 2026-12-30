import Paper.EffectTableSampler
import Paper.EffectTablePolynomial

/-!
# Polynomial bound for the complete integer product-basis sampler

The same bound applies to every permutation of the four matchings and to
every seed. The cost of providing the input words is separate. The scale
factor 512 supplies the extra fractional digits for local noise probabilities.
-/

set_option autoImplicit false
namespace Paper.EffectTableSampler
open Paper.Circuit Paper.ChannelsConcrete Paper.CycleCircuit Paper.CyclePrecision
open Paper.EffectPrecision (Code)
open Paper.CycleColumns (PolynomialIn precisionAt labelCostAt)
open Paper.ReadoutSeeds (Seed)
open Paper.OracleInput (bits gateBits rows rows_le)
open Paper.DepthGeometry (Cyclic)

def costAtScale (d K n S : ℕ) : ℕ :=
  EffectTable.budget d (bits n S) (precisionAt d n S) n +
    labelCostAt d K n S + 2*n*bits n S

def costAt (d K n S : ℕ) : ℕ := costAtScale d K n (512*S)

theorem costAtScale_polynomial (d K : ℕ) : PolynomialIn (costAtScale d K) := by
  open Paper.CycleColumns.PolynomialIn in
  exact ((EffectTable.budget_polynomial d bitLength (CycleColumns.precision_polynomial d)).add
    (CycleColumns.labelCost_polynomial d K)).add (((const 2).mul sites).mul bitLength)

/-- A fixed enlargement of the accuracy parameter changes only the
coefficient in the polynomial boundedness certificate. -/
theorem scale_polynomial {f : ℕ → ℕ → ℕ} (hf : PolynomialIn f) (a : ℕ) :
    PolynomialIn (fun n S => f n (a*S)) := by
  obtain ⟨C,k,h⟩ := hf
  refine ⟨C*(a+1)^k,k,fun n S => (h _ _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

theorem cost_polynomial (d K : ℕ) : PolynomialIn (costAt d K) :=
  scale_polynomial (costAtScale_polynomial d K) 512

variable {σ : ℕ → Fin 4} {L d S : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates σ L d} {z : Input σ L d}

theorem sample_costAtScale (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) (bits (L*L) S)) (hz : Answers U (gateBits L d S + 10) z)
    (K : ℕ) (seed : Seed L (bits (L*L) S)) :
    (sample (gateBits L d S) (rows L K S) H z seed).2 ≤ costAtScale d K (L*L) S := by
  refine (sample_cost hσ hL hd hH hz (rows_le _ _ _) seed).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_left (CycleColumns.labelCostAt_bound L d K S) _) _

theorem sample_costAt (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) (bits (L*L) (512*S)))
    (hz : Answers U (gateBits L d (512*S) + 10) z)
    (K : ℕ) (seed : Seed L (bits (L*L) (512*S))) :
    (sample (gateBits L d (512*S)) (rows L K (512*S)) H z seed).2 ≤ costAt d K (L*L) S :=
  sample_costAtScale hσ hL hd hH hz K seed

/-- The constants are chosen before the matching permutation, effect
codes, gate replies, grid, requested accuracy and random words. -/
theorem uniform_polynomial (d K : ℕ) (hd : 4 ≤ d) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L S : ℕ), 2 ≤ L →
      ∀ (H : Site L → Code) (M : Site L → QubitChannel)
        (U : Gates σ L d) (z : Input σ L d),
      (∀ i, (H i).Valid (M i) (bits (L*L) (512*S))) →
      Answers U (gateBits L d (512*S) + 10) z →
      ∀ seed : Seed L (bits (L*L) (512*S)),
        let r := gateBits L d (512*S)
        let w := rows L K (512*S)
        let p := (CycleEffectTable.machine (bits (L*L) (512*S)) r H z).1
        let y := sample r w H z seed
        y.1 = LabelWords.simulate p.1 w p.2 seed ∧ y.2 ≤ C*(L*L+S+1)^k := by
  obtain ⟨C,k,h⟩ := cost_polynomial d K
  exact ⟨C,k,fun _ hσ _ _ hL _ _ _ _ hH hz seed =>
    ⟨sample_eq hσ hL hd hH hz (rows_le _ _ _) seed,
      (sample_costAt hσ hL hd hH hz K seed).trans (h _ _)⟩⟩

end Paper.EffectTableSampler
