import Paper.ObservableProgramExact
import Paper.ObservableCostDyadic

/-!
# Cost and trace error for the same finite-word program

Run the sampler on independent seeds, evaluate a signed common-denominator
word for each sample, then decode the output of the bit-by-bit accumulator.
The mean modulus error is taken directly against the quantum trace.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {R X : Type*} {m A B b : ℕ}

/-- The rational number represented by the binary output. -/
def decoded (run : R → X × ℕ) (b : ℕ) (g : X → ℤ × ℕ) (r : Fin m → R) : ℚ :=
  let y := (ObservableCost.estimate run b g r).1
  (y.1 : ℚ) / y.2

/-- Correct decoding with a positive denominator and bounded word lengths. -/
theorem output_spec {run : R → X × ℕ} {g : X → ℤ × ℕ}
    (hrun : ∀ x, (run x).2 ≤ A) (hg : ∀ x, (g x).2 ≤ B)
    (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1)) (hm : 0 < m) (r : Fin m → R) :
    let y := ObservableCost.estimate run b g r
    decoded run b g r = estimate (fun u => (run u).1) b (fun x => (g x).1) r ∧
      0 < y.1.2 ∧ y.1.1.natAbs < 2^ObservableCost.digits b m ∧
      y.1.2 < 2^ObservableCost.digits b m ∧ y.2 ≤ ObservableCost.budget A B b m := by
  have hy := ObservableCost.estimate_size hrun hg hmag r
  obtain ⟨he,hc⟩ := ObservableCost.estimate_spec hrun hg hmag r
  refine ⟨ObservableCost.estimate_rat hrun hg hmag r, ?_, hy.1, hy.2, hc⟩
  rw [he]
  exact denominator_pos b hm

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype R]

def costedMAE (N : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I)
    (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ) (b : ℕ)
    (g : (I → Bool) → ℤ × ℕ) (m : ℕ) : ℝ :=
  (∑ r : Fin m → R, ‖(decoded run b g r : ℂ) - target N V ψ f‖) /
    Fintype.card (Fin m → R)

theorem costedMAE_eq (N : I → QubitChannel) (V : I → Gate Qubit) (ψ : State I)
    (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ) (b : ℕ)
    (g : (I → Bool) → ℤ × ℕ) (m : ℕ) (hrun : ∀ r, (run r).2 ≤ A)
    (hg : ∀ x, (g x).2 ≤ B) (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1)) :
    costedMAE N V ψ run f b g m =
      mae N V ψ (fun r => (run r).1) f b (fun x => (g x).1) m := by
  have h (r : Fin m → R) :
      decoded run b g r = estimate (fun u => (run u).1) b (fun x => (g x).1) r :=
    ObservableCost.estimate_rat hrun hg hmag r
  simp_rw [costedMAE, mae, h]

variable [Nonempty R] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem costed_estimation_of_bound (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (b : ℕ) (g : (I → Bool) → ℤ × ℕ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1))
    (hg : ∀ x, |value b (fun y => (g y).1) x - f x| ≤ ε/2)
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (hrep : 4 / ε^2 ≤ (m : ℝ)) (hrun : ∀ a r, (run a r).2 ≤ A)
    (hgcost : ∀ x, (g x).2 ≤ B) :
    (∀ a (r : Fin m → R), (ObservableCost.estimate (run a) b g r).2 ≤
      ObservableCost.budget A B b m) ∧
    Integrable (fun a => costedMAE N V (ψ a) (run a) f b g m) μ ∧
      (∫ a, costedMAE N V (ψ a) (run a) f b g m ∂μ) ≤ 3 * ε := by
  refine ⟨fun a r => (ObservableCost.estimate_spec (hrun a) hgcost hmag r).2, ?_⟩
  simp_rw [show ∀ a, costedMAE N V (ψ a) (run a) f b g m =
    mae N V (ψ a) (fun r => (run a r).1) f b (fun x => (g x).1) m from
      fun a => costedMAE_eq _ _ _ _ _ _ _ _ (hrun a) hgcost hmag]
  exact estimation N V ψ (fun a r => (run a r).1) f b (fun x => (g x).1)
    hp hq hf hε hg hi ht hrep

/-- A pointwise approximation to a bounded observable gives the needed
word bound automatically throughout the unit accuracy range. -/
theorem costed_estimation (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (b : ℕ) (g : (I → Bool) → ℤ × ℕ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ 1)
    (hg : ∀ x, |value b (fun y => (g y).1) x - f x| ≤ ε/2)
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (hrep : 4 / ε^2 ≤ (m : ℝ)) (hrun : ∀ a r, (run a r).2 ≤ A)
    (hgcost : ∀ x, (g x).2 ≤ B) :
    (∀ a (r : Fin m → R), (ObservableCost.estimate (run a) b g r).2 ≤
      ObservableCost.budget A B b m) ∧
    Integrable (fun a => costedMAE N V (ψ a) (run a) f b g m) μ ∧
      (∫ a, costedMAE N V (ψ a) (run a) f b g m ∂μ) ≤ 3 * ε :=
  costed_estimation_of_bound N V ψ run f b g hp hq hf hε (numerator_bound hε_le hf hg)
    hg hi ht hrep hrun hgcost

section Oracle

open ObservableCost

/-- Each response can have its own dyadic denominator. A guard bit
and the fixed-point adapter suffice with the sampler's precision schedule. -/
theorem oracle_estimation (N : I → QubitChannel) (V : I → Gate Qubit)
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
    let b := precision n M
    let m := repetitions M
    let eval := response B b g
    (∀ a (r : Fin m → R), (ObservableCost.estimate (run a) b eval r).2 ≤
      budget A (responseBudget B b) b m) ∧
    Integrable (fun a => costedMAE N V (ψ a) (run a) f b eval m) μ ∧
      (∫ a, costedMAE N V (ψ a) (run a) f b eval m ∂μ) ≤ 3 * ε :=
  costed_estimation_of_bound N V ψ run f _ _ hp hq hf hε (hg.magnitude hf)
    (hg.accurate hn hε hM) hi ht (repetitions_le hε hM) hrun hg.cost

end Oracle

end
end Paper.ObservableProgram
