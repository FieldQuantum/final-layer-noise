import Paper.LiteralScale
import Paper.DepthProofThreshold
import Paper.EffectResult
import Paper.OracleInputRunnable

/-!
# Explicit depth for the binary samplers

Choose all depth-dependent constants before the phase and permutation
of the four matchings, the grid size, the required accuracy and the noise.
S1 and S5/S7 use the same rate constant and window coefficient.
-/
set_option autoImplicit false
namespace Paper.Article
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Raw Sufficient)
open Paper.CycleColumns (PolynomialIn)
variable {σ : ℕ → Fin 4} {L d K m A B : ℕ} {γ ε Z : ℝ}
noncomputable section

theorem sampling (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      CyclePrecision.Simulation σ d K Z ∧ EffectSampler.Simulation σ d K Z := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  exact ⟨K,Z,hk,hZ,fun {_} hσ =>
    ⟨CyclePrecision.simulation_with_constants (H hσ) hK hk hZ hz,
     EffectSampler.with_constants hσ (by omega) (H hσ) hK hk hZ hz⟩⟩

theorem main (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      CyclePrecision.OracleGuarantee σ d K Z := by
  obtain ⟨K,Z,hk,hZ,H⟩ := sampling hd
  exact ⟨K,Z,hk,hZ,fun {_} hσ => (H hσ).1.service⟩

theorem fixed_accuracy (hd : 550 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (K : ℕ) (Z loss : ℝ), 0 < K ∧ 0 < Z ∧ 0 < loss ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → CyclePrecision.OracleGuarantee σ d K Z) ∧
      ∀ n : ℕ, loss ≤ n →
        0 < loss / n ∧ loss / n ≤ 1 ∧ (n:ℝ) * (loss / n) = loss ∧ Sufficient Z n (loss / n) ε := by
  obtain ⟨K,Z,hk,hZ,H⟩ := main hd
  have hl := mul_pos hZ (log_pos (show 1 < 2/ε from (lt_div_iff₀ he).mpr (by linarith)))
  refine ⟨K,Z,_,hk,hZ,hl,H,fun n hn => ?_⟩
  have hp := hl.trans_le hn
  have heq := mul_div_cancel₀ (Z * log (2/ε)) hp.ne'
  exact ⟨div_pos hl hp,(div_le_one hp).mpr hn,heq,Or.inl heq.ge⟩

theorem admissible [Nonempty (Site L)] {M : Site L → QubitChannel}
    (p : EffectSampler.Simulation σ d K Z) (hL : 1 ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1) (hm : 1 ≤ ε*m)
    (hr : L = 1 ∨ Sufficient Z (L*L) (EffectSampler.common M) ε)
    (a : EffectSampler.Effects L) : EffectSampler.Meets σ L d K A m M a ε := by
  rcases hr with hr|hr
  · subst L
    refine ⟨fun _ => ε,integrable_const _,by simp,fun _ _ hs => ?_⟩
    refine (EffectSampler.singleton_tv hs K).trans ?_
    have hb := EffectSampler.finite_budget 1 he hm
    simp only [Nat.cast_one, one_mul] at hb
    linarith
  · exact p.accurate hL he he' hm hr a

end
end Paper.Article
