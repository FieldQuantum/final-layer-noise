import Paper.ObservableProgramProductWords
import Paper.ObservableProgramScheduled

/-!
# Trace estimation of Hermitian products from local value services

The accumulator accepts arbitrary encodings of the local dyadics. We ask
for n extra places per factor so an elementary bound of 2 on the adapted
factors is sufficient. Neither rounding intermediate products nor dividing
by small eigenvalues is needed.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset Paper.ObservableCost Paper.CycleColumns FinalLayer
open Paper.Circuit Paper.ChannelsConcrete MeasureTheory
open scoped Matrix.L2OpNorm
noncomputable section

variable {I : Type*} {n p B b : ℕ}

/-- A factor can be zero or negative. -/
theorem product_error (s : Finset I) {f g : I → ℝ} {δ : ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hδ : δ ≤ 1) (hg : ∀ i, |g i - f i| ≤ δ) :
    |(∏ i ∈ s, g i) - ∏ i ∈ s, f i| ≤ (2^s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_not_mem hi]
    have hu : |g i| ≤ 2 := by
      have h := abs_sub_le (g i) (f i) 0
      rw [sub_zero,sub_zero] at h
      linarith [hf i,hg i]
    have hv : |∏ j ∈ s, f j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
    apply (abs_sub_le _ (g i * ∏ j ∈ s, f j) _).trans
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hu ih (abs_nonneg _) (by norm_num))
      (mul_le_mul (hg i) hv (abs_nonneg _) ((abs_nonneg _).trans (hg i)))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

section Product

variable [Fintype I] (e : Fin n ≃ I)
  {g : I → ℕ → Bool → OracleInput.Dyad × ℕ} {f : I → Bool → ℝ}

theorem productOracle_valid (hf : ∀ i j, |f i j| ≤ 1)
    (hg : ∀ i, ResponseFits (f i) (g i) B (p+n)) (x : I → Bool) :
    OracleInput.Valid p (∏ i, f i (x i)) (productOracle e B g p x).1 := by
  let u := fun i => (response B (p+n) (g (e i)) (x (e i))).1
  let t := fun i => (u i : ℝ) / 2^(p+n)
  have hb : ∀ i, |t i - f (e i) (x (e i))| ≤ 1/(2:ℝ)^(p+n) :=
    fun i => (hg _).error _
  have ht := product_error univ (f := fun i => f (e i) (x (e i))) (g := t)
    (fun _ => hf _ _) (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) hb
  have he : OracleInput.value (productOracle e B g p x).1 = ∏ i, t i := by
    rw [(productOracle_spec e hf hg x).1]
    change ((∏ i, u i : ℤ) : ℝ) / 2^(n*(p+n)) = ∏ i, (u i : ℝ) / 2^(p+n)
    rw [Int.cast_prod,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      ← pow_mul,Nat.mul_comm n]
  rw [OracleInput.Valid,he,← Equiv.prod_comp e (fun i => f i (x i)),abs_sub_comm]
  refine ht.trans ?_
  rw [card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1))
    (by positivity : 0 ≤ 1/(2:ℝ)^(p+n))).trans
  rw [pow_add]
  exact le_of_eq (by field_simp; ring)

theorem productOracle_fits (hf : ∀ i j, |f i j| ≤ 1)
    (hg : ∀ i, ResponseFits (f i) (g i) B (b+1+n)) :
    ResponseFits (fun x => ∏ i, f i (x i)) (productOracle e B g)
      (productBudget B n (b+1)) b :=
  ⟨productOracle_valid e hf hg, fun x => (productOracle_spec e hf hg x).2.1,
    fun x => (productOracle_spec e hf hg x).2.2⟩

end Product

section Cost
open PolynomialIn

theorem productBudget_polynomial {A q : ℕ → ℕ → ℕ} (hA : PolynomialIn A)
    (hq : PolynomialIn q) :
    PolynomialIn (fun n M => productBudget (A n M) n (q n M)) := by
  have hw := (sites.add (const 1)).mul ((hq.add sites).add (const 1))
  have hs := (const 1024).mul ((((sites.add hq).add (const 3)).add (const 1)).pow 2)
  have ht := (response_polynomial hA (hq.add sites)).add
    ((const 512).mul ((hw.add (const 1)).pow 2))
  exact (hs.add (sites.mul ht)).add ((const 64).mul (hw.add (const 1)))

theorem product_polynomial {A B : ℕ → ℕ → ℕ} (hA : PolynomialIn A) (hB : PolynomialIn B) :
    PolynomialIn (fun n M => totalBudget (A n M)
      (productBudget (B n M) n (precision n M+1)) n M) :=
  total_polynomial hA (productBudget_polynomial hB (precision_polynomial.add (const 1)))

end Cost

section Hermitian

variable {J : Type} [Fintype J] [DecidableEq J] {T : J → Mat Qubit}
  (h : ∀ i, (T i).IsHermitian) (e : Fin n ≃ J)
  {R : Type*} [Fintype R] [Nonempty R] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ}

/-- Use the physical product operator as the target of the estimator. -/
def productMAE (N : J → QubitChannel) (ψ : State J)
    (run : R → (J → Bool) × ℕ) (T : J → Mat Qubit)
    (g : J → ℕ → Bool → OracleInput.Dyad × ℕ) (M B : ℕ) : ℝ :=
  (∑ r : Fin (repetitions M) → R,
    let G := productBudget B n (precision n M+1)
    let y := (scheduled n M G run (productOracle e B g) r).1
    ‖(((y.1 : ℚ) / y.2 : ℚ) : ℂ) -
      (BasisTrace.tensor T * BasisTrace.noisyState N (BasisTrace.pureDensity ψ)).trace‖) /
    Fintype.card (Fin (repetitions M) → R)

omit [Nonempty R] in
theorem productMAE_eq (N : J → QubitChannel) (ψ : State J)
    (run : R → (J → Bool) × ℕ)
    (g : J → ℕ → Bool → OracleInput.Dyad × ℕ) (M B : ℕ) :
    productMAE e N ψ run T g M B =
      scheduledMAE N (WalshProduct.spectralBasis h) ψ run (WalshProduct.productValue h)
        (productOracle e B g) n M (productBudget B n (precision n M+1)) := by
  simp only [productMAE, scheduledMAE, target, WalshProduct.tensor_observable h]

/-- A bound on the service cost of individual local eigenvalues suffices.
The expected-TV hypothesis refers to measurements in the exact eigenbases. -/
theorem product_estimation (N : J → QubitChannel)
    (ψ : Ω → State J) (run : Ω → R → (J → Bool) × ℕ)
    (g : J → ℕ → Bool → OracleInput.Dyad × ℕ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N (WalshProduct.spectralBasis h) (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    (hf : ∀ i, ‖T i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hn : 1 ≤ n) (hM : 1/ε ≤ (M : ℝ))
    (hg : ∀ i, ResponseFits (fun j => (h i).eigenvalues (boolToQubit j))
      (g i) B (precision n M + 1 + n))
    (hi : Integrable (fun a => tv (BasisTrace.law N (WalshProduct.spectralBasis h) (ψ a))
      (law (fun r => (run a r).1))) μ)
    (ht : (∫ a, tv (BasisTrace.law N (WalshProduct.spectralBasis h) (ψ a))
      (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (hrun : ∀ a r, (run a r).2 ≤ A) :
    let G := productBudget B n (precision n M+1)
    (∀ a (r : Fin (repetitions M) → R),
      (scheduled n M G (run a) (productOracle e B g) r).2 ≤ totalBudget A G n M) ∧
    Integrable (fun a => productMAE e N (ψ a) (run a) T g M B) μ ∧
      (∫ a, productMAE e N (ψ a) (run a) T g M B ∂μ) ≤ 3 * ε := by
  have hg' : ResponseFits (WalshProduct.productValue h) (productOracle e B g)
      (productBudget B n (precision n M+1)) (precision n M) :=
    productOracle_fits e
      (fun i j => (WalshProduct.abs_eigenvalue (h i) (boolToQubit j)).trans (hf i)) hg
  simp_rw [productMAE_eq h]
  exact scheduled_estimation N _ ψ run _ _ hp hq (WalshProduct.productValue_bound h hf)
    hε hn hM hg' hi ht hrun

end Hermitian

end
end Paper.ObservableProgram
