import Paper.WalshProductSpectrum
import Paper.BasisTraceProduct
import Paper.Manuscript

/-!
# Finite-seed estimator with the physical trace as its target

The error is the complex modulus of the difference between the
empirical estimate and the matrix trace on the depolarized state.
The local eigenbasis and the function approximation are fixed before
drawing the circuit.
-/

set_option autoImplicit false
namespace Paper.WalshProduct

open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.AdaptiveWindow
open Paper.FinitePrecision Paper.SpecialUnitary Paper.ObservableMean
open scoped Matrix.L2OpNorm

noncomputable section

def traceMAE {I : Type} [Fintype I] [DecidableEq I] (O ρ : Mat (Config I))
    (q h : (I → Bool) → ℝ) (M : ℕ) : ℝ :=
  ∑ xs : Fin M → (I → Bool), iid q xs * ‖(empirical h xs : ℂ) - (O * ρ).trace‖

theorem traceMAE_eq {I : Type} [Fintype I] [DecidableEq I] (N : I → QubitChannel)
    (V : I → Gate Qubit) (ψ : State I) (f q h : (I → Bool) → ℝ) (M : ℕ) :
    traceMAE (BasisTrace.observable V f) (BasisTrace.noisyState N (BasisTrace.pureDensity ψ))
      q h M = roundedMAE (BasisTrace.law N V ψ) q f h M := by
  unfold traceMAE roundedMAE
  simp only [BasisTrace.trace_eq_law_mean, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- The physical state prepared by a circuit and then depolarized. -/
def depolarized {L d : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (A : SpecialGates L d) :
    Mat (Config (Site L)) :=
  BasisTrace.noisyState (fun _ => depolarizingChannel γ h0 h1)
    (BasisTrace.pureDensity (circuitState L d (embed A)))

/-- Corollary 3 for the matrix observable in its physical output basis. -/
theorem trace_estimator :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ) (f h : (Site L → Bool) → ℝ),
        2 ≤ L → ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 →
        (∀ x, |f x| ≤ 1) → (∀ x, |h x - f x| ≤ ε/6) →
        let n := L*L
        let w := window L ((K/3) * log (↑n / (ε/6)))
        let b := coinBits n (ε/6)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A : SpecialGates L d =>
          traceMAE (BasisTrace.observable V f) (depolarized h0 h1 A)
            (ProductBasis.law γ w b (ProductBasis.rotate V (embed A))) h ⌈36/ε^2⌉₊
        K * log (↑n / ε) ≤ ↑n * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε := by
  obtain ⟨d₀,hd₀,H⟩ := Paper.Manuscript.observable
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  obtain ⟨K,hK,Hd⟩ := H d hd
  refine ⟨K,hK,?_⟩
  intro L V γ ε f h hL h0 h1 hε hε' hf hh n w b μ err hz
  unfold err depolarized
  simp only [traceMAE_eq, BasisTrace.law_depolarizing_fill]
  exact Hd L V γ ε f h hL h0 h1 hε hε' hf hh hz

/-- Specialization to a tensor product of arbitrary Hermitian single-site
operators. Only the local eigenvalue bound and the stated accuracy for
evaluating the product on each sample enter the error estimate. -/
theorem product_estimator :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (O : Site L → Mat Qubit) (ho : ∀ i, (O i).IsHermitian)
        (γ ε : ℝ) (h : (Site L → Bool) → ℝ),
        2 ≤ L → ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 →
        (∀ i, ‖O i‖ ≤ 1) → (∀ x, |h x - productValue ho x| ≤ ε/6) →
        let n := L*L
        let w := window L ((K/3) * log (↑n / (ε/6)))
        let b := coinBits n (ε/6)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A : SpecialGates L d =>
          traceMAE (BasisTrace.tensor O) (depolarized h0 h1 A)
            (ProductBasis.law γ w b (ProductBasis.rotate (spectralBasis ho) (embed A)))
            h ⌈36/ε^2⌉₊
        K * log (↑n / ε) ≤ ↑n * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε := by
  obtain ⟨d₀,hd₀,H⟩ := trace_estimator
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  obtain ⟨K,hK,Hd⟩ := H d hd
  refine ⟨K,hK,?_⟩
  intro L O ho γ ε h hL h0 h1 hε hε' hn hh n w b μ err hz
  unfold err
  rw [tensor_observable ho]
  exact Hd L (spectralBasis ho) γ ε (productValue ho) h hL h0 h1 hε hε'
    (productValue_bound ho hn) hh hz

end
end Paper.WalshProduct
