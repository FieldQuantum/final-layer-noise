import Paper.OperationalUniformTape
import Paper.AllToAll

/-! # S8 for independent U(4) gates

The fixed-set and readout conclusions use the same absolute constant as for
SU(4). Each observable is the TV error, or its square, of one realization.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Finset Real Paper.AllToAll Paper.Circuit
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {n d : ℕ} {ε γ : ℝ}

/-- Continuous observables of the fixed-set error have identical expectations. -/
theorem fixed_transfer (d : ℕ) (S : Finset V) {g : ℝ → ℝ} (hg : Continuous g) :
    haarMean d (fun ψ => g (fixedError S ψ)) =
      expectation d (fun ψ => g (fixedError S ψ)) := by
  apply haarMean_eq d (hg.comp (continuous_fixedError S))
  intro ψ φ h
  simp only [Function.comp_apply,fixedError,h]

/-- Depolarization is a channel on the output. Its action on the measured
law depends only on the Born probabilities, so the phase transfer applies. -/
theorem noisy_transfer (d : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) :
    haarMean d (fun ψ : State V => g (noisyError h0 h1 ψ)) =
      expectation d (fun ψ : State V => g (noisyError h0 h1 ψ)) := by
  apply haarMean_eq d (hg.comp (continuous_noisyError h0 h1))
  intro ψ φ h
  simp only [Function.comp_apply,noisyError,SquareFar.noisyBorn_depolarizing,h]

theorem noisy_mean_eq (d : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    haarMean d (noisyError (V := V) h0 h1) = expectation d (noisyError (V := V) h0 h1) :=
  noisy_transfer d h0 h1 continuous_id

/-- Finite statement of the S8 proposition when Haar means Haar on U(4).
The erased set is fixed outside the matching and gate expectations.
All hypotheses here are finite-size hypotheses. -/
theorem uniform_sampling_u4 (heven : Even n) (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1/2)
    (hd : 100 * log ((n : ℝ)/ε) ≤ d) :
    (∀ S : Finset (Fin n),
      4 * haarMean d (fun ψ => fixedError S ψ ^ 2) ≤ (1/2 : ℝ)^S.card + ε^2 ∧
      (2 * (log (1/ε) / log 2) ≤ (S.card : ℝ) →
        haarMean d (fixedError S) ≤ ε)) ∧
    (∀ (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1),
      4 * haarMean d (fun ψ : State (Fin n) => noisyError h0 h1 ψ ^ 2) ≤
        (1-γ/2)^n + ε^2 ∧
      (4 * log (1/ε) ≤ n * γ →
        haarMean d (noisyError (V := Fin n) h0 h1) ≤ ε)) := by
  obtain ⟨hs,hr⟩ := uniform_sampling_log heven hn hε hε' hd
  constructor
  · intro S
    have hm : haarMean d (fixedError S) = expectation d (fixedError S) :=
      fixed_transfer d S continuous_id
    rw [hm, fixed_transfer d S (g := fun x => x ^ 2) (continuous_id.pow 2)]
    exact hs S
  · intro γ h0 h1
    rw [noisy_mean_eq, noisy_transfer d h0 h1 (g := fun x => x ^ 2) (continuous_id.pow 2)]
    exact hr γ h0 h1

end
end Paper.OperationalUniform
