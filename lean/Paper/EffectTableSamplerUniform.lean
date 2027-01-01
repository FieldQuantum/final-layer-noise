import Paper.EffectTableCounter
import Paper.EffectTableSamplerPolynomial

/-!
# Arbitrary polynomial precision schedules

The two precision parameters need only be bounded by polynomial functions.
The certificate holds for every smaller window, including the case in which
the prescribed window has switched to full history.
-/

set_option autoImplicit false
namespace Paper.EffectTableSampler
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.TensorCost
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.CycleColumns (PolynomialIn)
open Paper.ReadoutSeeds (Seed)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectPrecision (Code)
open Paper.OracleInput (rows dimensionBound dimension_le)

variable {B R : ℕ → ℕ → ℕ}

def envelope (d K : ℕ) (B R : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  4 * sampleBudget (dimensionBound d K n (512*m)) n d (R n m) (B n m)

theorem envelope_polynomial (d K : ℕ) (hb : PolynomialIn B) (hr : PolynomialIn R) :
    PolynomialIn (envelope d K B R) :=
  (PolynomialIn.const 4).mul (PolynomialIn.sample d
    (scale_polynomial (PolynomialIn.dimension d K) 512) hr hb)

theorem sample_envelope {σ : ℕ → Fin 4} {L d b r w K m : ℕ}
    {H : Site L → Code} {M : Site L → QubitChannel} {U : Gates σ L d} {z : Input σ L d}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z)
    (hb : b ≤ B (L*L) m) (hr : r ≤ R (L*L) m)
    (hw : w ≤ rows L K (512*m)) (seed : Seed L b) :
    (sample r w H z seed).2 ≤ envelope d K B R (L*L) m := by
  have hn : L ≤ L*L := by nlinarith
  have hD : stripDim L d w ≤ dimensionBound d K (L*L) (512*m) := by
    apply le_trans _ (dimension_le L d K (512*m))
    unfold stripDim
    gcongr
    decide
  apply (sample_total_cost hσ hL hd hH hz (hw.trans (OracleInput.rows_le _ _ _)) seed).trans
  unfold envelope sampleBudget width
  gcongr

theorem arbitrary_precision_bound (d K : ℕ) (hd : 4 ≤ d)
    (hB : PolynomialIn B) (hR : PolynomialIn R) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L m b r w : ℕ), 2 ≤ L →
      b ≤ B (L*L) m → r ≤ R (L*L) m → w ≤ rows L K (512*m) →
      ∀ (H : Site L → Code) (M : Site L → QubitChannel)
        (U : Gates σ L d) (z : Input σ L d),
      (∀ i, (H i).Valid (M i) b) → Answers U (r+10) z →
      ∀ seed : Seed L b, (sample r w H z seed).2 ≤ C*(L*L+m+1)^k := by
  obtain ⟨C,k,h⟩ := envelope_polynomial d K hB hR
  exact ⟨C,k,fun _ hσ _ _ _ _ _ hL hb hr hw _ _ _ _ hH hz seed =>
    (sample_envelope hσ hL hd hH hz hb hr hw seed).trans (h _ _)⟩

end Paper.EffectTableSampler
