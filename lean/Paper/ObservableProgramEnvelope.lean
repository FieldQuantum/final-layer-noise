import Paper.ObservableProgramScheduled

/-!
# Uniform error envelopes for the estimator

No regularity of the input answers is needed to dominate the conditional
seed average by an integrable function of the circuit. The sampler and its
input table are fixed during each batch of independent seed words.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.ObservableCost
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {ε : ℝ} {n M : ℕ}

section Fixed

variable {R : Type*} [Fintype R] [Nonempty R] {A B : ℕ}

theorem scheduled_le (N : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I)
    (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : ℕ → (I → Bool) → OracleInput.Dyad × ℕ)
    (hf : ∀ x, |f x| ≤ 1) (he : 0 < ε) (hn : 1 ≤ n) (hM : 1/ε ≤ (M:ℝ))
    (hg : ResponseFits f g B (precision n M)) (hrun : ∀ r, (run r).2 ≤ A) :
    scheduledMAE N V ψ run f g n M B ≤
      2 * tv (BasisTrace.law N V ψ) (law (fun r => (run r).1)) + ε := by
  have hc : 1 / (ε/2)^2 ≤ (repetitions M : ℝ) := by
    rw [show 1 / (ε/2)^2 = 4 / ε^2 by field_simp; ring]
    exact repetitions_le he hM
  obtain ⟨hm,hs⟩ := ObservableMean.sample_count (half_pos he) hc
  rw [scheduledMAE_eq,costedMAE_eq _ _ _ _ _ _ _ _ hrun hg.cost (hg.magnitude hf)]
  exact (mae_bound _ _ _ _ _ _ _ hf (hg.accurate hn he hM) hm).trans (by linarith)

end Fixed

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem envelope_integral {G : Ω → ℝ} (hG : Integrable G μ)
    (hE : (∫ a, G a ∂μ) ≤ ε) :
    Integrable (fun a => 2 * G a + ε) μ ∧ (∫ a, 2 * G a + ε ∂μ) ≤ 3 * ε := by
  refine ⟨(hG.const_mul 2).add (integrable_const _),?_⟩
  rw [integral_add (hG.const_mul 2) (integrable_const _),integral_const_mul,
    show (∫ _ : Ω, ε ∂μ) = ε by simp]
  linarith

theorem scheduled_envelope (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (f : (I → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (he : 0 < ε) (hn : 1 ≤ n) (hM : 1/ε ≤ (M:ℝ))
    {G : Ω → ℝ} (hG : Integrable G μ) (hE : (∫ a, G a ∂μ) ≤ ε) :
    ∃ H : Ω → ℝ, Integrable H μ ∧ (∫ a, H a ∂μ) ≤ 3 * ε ∧
      ∀ (a : Ω) {R : Type*} [Fintype R] [Nonempty R] {A B : ℕ}
        (run : R → (I → Bool) × ℕ) (g : ℕ → (I → Bool) → OracleInput.Dyad × ℕ),
        ResponseFits f g B (precision n M) → (∀ r, (run r).2 ≤ A) →
        tv (BasisTrace.law N V (ψ a)) (law (fun r => (run r).1)) ≤ G a →
        scheduledMAE N V (ψ a) run f g n M B ≤ H a := by
  obtain ⟨hi,ht⟩ := envelope_integral hG hE
  refine ⟨_,hi,ht,?_⟩
  intro a R _ _ A B run g hg hrun htv
  exact (scheduled_le N V (ψ a) run f g hf he hn hM hg hrun).trans
    (add_le_add (mul_le_mul_of_nonneg_left htv (by norm_num)) le_rfl)

end
end Paper.ObservableProgram
