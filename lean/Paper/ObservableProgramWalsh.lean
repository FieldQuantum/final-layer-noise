import Paper.ObservableProgramScheduled
import Paper.WalshProductPhysical

/-!
# A scheduled estimator for the Walsh observable

Pair selection is fixed wiring. The Boolean parity circuit writes the
sign bit, with two additional constant output bits for magnitude and
exponent. The observable service needs no precision-dependent inputs.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open ObservableCost Paper.CycleColumns
open scoped Matrix.L2OpNorm

variable {I : Type} {l : ℕ} (e : Fin l ⊕ Fin l ≃ I)

/-- Exact ±1 oracle in binary signed-magnitude format. -/
def signOracle (_p : ℕ) (x : I → Bool) : OracleInput.Dyad × ℕ :=
  let t := WalshProduct.pairs (fun i => x (e (.inl i))) (fun i => x (e (.inr i)))
  ((if WalshProduct.parity t then -1 else 1, 0), 2*l + 2)

theorem sign_service (p : ℕ) (x : I → Bool) :
    WalshProduct.Executes (WalshProduct.paired e x) (WalshProduct.parity (WalshProduct.paired e x))
      (2*l) ∧
    (signOracle e p x).2 = 2*l+2 ∧
    OracleInput.value (signOracle e p x).1 = WalshProduct.physicalValue e x := by
  obtain ⟨h,hv⟩ := WalshProduct.physical_evaluate e x
  refine ⟨h,rfl,?_⟩
  rw [← hv]
  simp [OracleInput.value, signOracle, WalshProduct.paired, apply_ite Int.cast]

theorem sign_fits (b : ℕ) :
    ResponseFits (WalshProduct.physicalValue e) (signOracle e) (2*l+2) b := by
  refine ⟨?_,?_,fun x => (sign_service e _ x).2.1.le⟩
  · intro x
    rw [OracleInput.Valid, (sign_service e _ x).2.2, sub_self, abs_zero]
    positivity
  · intro x
    have ht : 1 < 2^(2*l+2) := Nat.one_lt_two_pow (by omega)
    simp only [OracleInput.Encoded, signOracle]
    split <;> exact ⟨ht, (Nat.zero_lt_one.trans ht)⟩

theorem sign_polynomial {A : ℕ → ℕ → ℕ} (hA : PolynomialIn A) :
    PolynomialIn (fun n M => totalBudget (A n M) (n+2) n M) :=
  total_polynomial hA (PolynomialIn.sites.add (PolynomialIn.const 2))

noncomputable section

variable [Fintype I] [DecidableEq I] {R : Type*} [Fintype R] [Nonempty R]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ℕ}

/-- The estimation and the lower bound use exactly the same physical register,
measurement basis and diagonal function. The representation bound allows
arbitrary complex local matrices in each summand. -/
theorem sign_estimation (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hl : 0 < l) (hM : 1/ε ≤ (M : ℝ))
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (hrun : ∀ a r, (run a r).2 ≤ A) :
    let n := 2*l
    let B := n+2
    let f := WalshProduct.physicalValue e
    let err := fun a => scheduledMAE N V (ψ a) (run a) f (signOracle e) n M B
    (∀ a (r : Fin (repetitions M) → R), (scheduled n M B (run a) (signOracle e) r).2 ≤
      totalBudget A B n M) ∧
    Integrable err μ ∧ (∫ a, err a ∂μ) ≤ 3 * ε ∧
    (∀ {J : Type} [Fintype J] (T : J → I → Mat Qubit) {η : ℝ},
      ‖BasisTrace.observable V f - ∑ j, BasisTrace.tensor (T j)‖ ≤ η →
      (1 - η^2) * (2^l : ℝ) ≤ Fintype.card J) := by
  obtain ⟨hc,hm,he⟩ := scheduled_estimation N V ψ run _ _ hp hq
    (WalshProduct.physical_value_bound e) hε (n := 2*l) (by omega) hM (sign_fits e _)
    hi ht hrun
  exact ⟨hc,hm,he,fun T _ h => WalshProduct.physical_product_lower e V T h⟩

end
end Paper.ObservableProgram
