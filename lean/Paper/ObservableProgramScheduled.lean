import Paper.ObservableProgramCost
import Paper.ObservableCostPolynomial

/-!
# Trace error for the estimator including the precision scheduler

The machine computes its repetition count and precision from n and M.
The polynomial is independent of the seed space and the instance.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open ObservableCost Paper.CycleColumns
noncomputable section

section Pointwise
variable {I : Type} [Fintype I] [DecidableEq I] {R : Type*} [Fintype R]

/-- Conditional absolute error of the actual scheduled output tape. -/
def scheduledMAE (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : ℕ → (I → Bool) → OracleInput.Dyad × ℕ) (n M B : ℕ) : ℝ :=
  (∑ r : Fin (repetitions M) → R,
    let y := (scheduled n M B run g r).1
    ‖(((y.1 : ℚ) / y.2 : ℚ) : ℂ) - target N V ψ f‖) /
    Fintype.card (Fin (repetitions M) → R)

theorem scheduledMAE_eq (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : ℕ → (I → Bool) → OracleInput.Dyad × ℕ) (n M B : ℕ) :
    scheduledMAE N V ψ run f g n M B =
      costedMAE N V ψ run f (precision n M) (response B (precision n M) g)
        (repetitions M) := by
  simp only [scheduledMAE, costedMAE, decoded, scheduled_eq]

variable [Nonempty R] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B : ℕ}

theorem scheduled_estimation (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : ℕ → (I → Bool) → OracleInput.Dyad × ℕ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1/ε ≤ (M : ℝ))
    (hg : ResponseFits f g B (precision n M))
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (hrun : ∀ a r, (run a r).2 ≤ A) :
    (∀ a (r : Fin (repetitions M) → R), (scheduled n M B (run a) g r).2 ≤
      totalBudget A B n M) ∧
    Integrable (fun a => scheduledMAE N V (ψ a) (run a) f g n M B) μ ∧
      (∫ a, scheduledMAE N V (ψ a) (run a) f g n M B ∂μ) ≤ 3 * ε := by
  refine ⟨fun a r => scheduled_cost hg hf (hrun a) r, ?_⟩
  simp_rw [scheduledMAE_eq]
  exact (oracle_estimation N V ψ run f g hp hq hf hε hn hM hg hi ht hrun).2

end Pointwise

/-- If the service and sampler bounds are uniform polynomials, the same
polynomial covers every ensemble satisfying the expected-TV estimate.
The input M is any integer upper bound for inverse accuracy. -/
theorem uniform_estimation {A B : ℕ → ℕ → ℕ} (hA : PolynomialIn A) (hB : PolynomialIn B) :
    ∃ C k : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
    {R : Type*} [Fintype R] [Nonempty R] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : ℕ → (I → Bool) → OracleInput.Dyad × ℕ)
    (_hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (_hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    (_hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (_hε : 0 < ε)
    {n M : ℕ} (_hn : 1 ≤ n) (_hM : 1/ε ≤ (M : ℝ))
    (_hg : ResponseFits f g (B n M) (precision n M))
    (_hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1))) μ)
    (_ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (_hrun : ∀ a r, (run a r).2 ≤ A n M),
    (∀ a (r : Fin (repetitions M) → R), (scheduled n M (B n M) (run a) g r).2 ≤
      C * (n + M + 1)^k) ∧
    Integrable (fun a => scheduledMAE N V (ψ a) (run a) f g n M (B n M)) μ ∧
      (∫ a, scheduledMAE N V (ψ a) (run a) f g n M (B n M) ∂μ) ≤ 3 * ε := by
  obtain ⟨C,k,h⟩ := total_polynomial hA hB
  refine ⟨C,k,?_⟩
  intro I _ _ R _ _ Ω _ μ _ N V ψ run f g hp hq hf ε hε n M hn hM hg hi ht hrun
  obtain ⟨hc,he⟩ := scheduled_estimation N V ψ run f g hp hq hf hε hn hM hg hi ht hrun
  exact ⟨fun a r => (hc a r).trans (h n M), he⟩

end
end Paper.ObservableProgram
