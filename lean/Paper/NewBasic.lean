import Paper.ArticleBinaryAccuracy
import Paper.OperationalCostResult

/-!
# Informal Theorem 1 of the arXiv manuscript

The loop returns both an output and its charge. The experiment below uses
the law of the first projection and charges the second projection on every
tape, adding the work of reading the binary accuracy stream. The service
bounds T and j are chosen after the width and loss constants. Neither
these bounds nor the polynomial prefactor enter the program.
-/

set_option autoImplicit false
namespace Paper.NewBasic
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents read first_exists)

/-- Performance of the indexed loop for every binary representation of
the tolerance and every measurable choice of admissible dyadic replies. -/
def Actual (d K T j B q : ℕ) (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ) : Prop :=
  ∀ (he : 0 < ε) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
  let R := read b (first_exists hb he)
  let M := R.1
  let μ := productHaar (Index σ L d)
  Fintype.card (Tape L M) = 2 ^ randomBits (L*L) M ∧
  ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
    (∀ X, (o X).Model (embed X) γ T j) →
    let F := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed X))) (LabelWords.empirical (fun s : Tape L M =>
        (OperationalCost.run (o X) K M none s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧
    ∀ X (s : Tape L M), (R.2 : ℝ) + ((OperationalCost.run (o X) K M none s).2 : ℝ) ≤
      3 * (40 * (2 / ε + 1) ^ 2 + B * (↑(L*L) + 2 / ε + 1) ^ q)

/-- Move both the probability and time guarantee to the same direct loop. -/
theorem actual_of_binary {d K : ℕ} {Z : ℝ} (H : Article.BinaryGuarantee d K Z) :
    ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 → Sufficient Z (L*L) γ ε →
    Actual d K T j B q σ L γ ε := by
  intro T j
  obtain ⟨B,q,h⟩ := H T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' hr he₀ hγ hγ' b hb R M μ
  obtain ⟨_,_,_,hseed,_,_,ht,hmean⟩ := h hσ L γ ε hL he he' hr hγ hγ' b hb
  refine ⟨hseed,?_⟩
  intro o ho hs F
  have heq : F = fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed X))) ((o X).distribution K M) := by
    funext X
    dsimp only [F]
    rw [(OperationalCost.laws (o X) K M).2.1]
  rw [heq]
  obtain ⟨hi,hbnd⟩ := hmean o ho hs
  refine ⟨hi,hbnd,?_⟩
  intro X s
  have h₁ : (R.2 : ℝ) + ((o X).time K M s : ℝ) ≤
      40 * (2 / ε + 1) ^ 2 + B * (↑(L*L) + 2 / ε + 1) ^ q :=
    (ht X (o X) (hs X)).2 s
  have h₂ : ((OperationalCost.run (o X) K M none s).2 : ℝ) ≤
      3 * ((o X).time K M s : ℝ) := by
    exact_mod_cast (OperationalCost.run_simulates (o X) K M s).2
  linarith [Nat.cast_nonneg (α := ℝ) R.2]

/-- Use the second arm of the two-threshold service guarantee. It includes
the one-site case without a comparison between log(1/ε) and log(2/ε). -/
theorem basic_of_binary {d K : ℕ} {Z : ℝ} (H : Article.BinaryGuarantee d K Z) :
    ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    Z * log (↑(L*L) / ε) ≤ ↑(L*L) * γ → Actual d K T j B q σ L γ ε := by
  intro T j
  obtain ⟨B,q,h⟩ := actual_of_binary H T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' hr
  have hn : (0 : ℝ) < ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  exact h hσ L γ ε hL he he' (Or.inr ((div_le_iff₀ hn).mpr (by rw [mul_comm γ]; exact hr)))

/-- Theorem 1, with n = L² and all constants in quantifier order. -/
theorem theorem_one {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    Z * log (↑(L*L) / ε) ≤ ↑(L*L) * γ → Actual d K T j B q σ L γ ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.binary_accuracy hd
  exact ⟨K,Z,hK,hZ,basic_of_binary H⟩

end Paper.NewBasic
