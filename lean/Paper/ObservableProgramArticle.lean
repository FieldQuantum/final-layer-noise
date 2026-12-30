import Paper.ArticleObservables
import Paper.ObservableProgramWalsh
import Paper.ObservableProgramProduct

/-!
# The two S7 examples with the full estimator

Both examples use the depth-550 theorem, finite seeds, and the effect
and gate tables for the requested product basis. The first evaluator
uses fixed Boolean wiring. The second builds the product value from
local dyadic eigenvalue replies.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset FinalLayer MeasureTheory Paper.Article
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Raw Sufficient)
open Paper.CycleColumns (PolynomialIn)
open Paper.EffectTableDepolarizing (RawBasis)
open Paper.ObservableCost (ResponseFits precision repetitions scheduled)
open Paper.OracleInput (Dyad)
open scoped Matrix.L2OpNorm
noncomputable section

variable {d : ℕ}

/-- The gate, rate and basis replies may be approximate. The sign
evaluation is exact for every measured string. -/
theorem article_sign (hd : 550 ≤ d) :
    ∃ (K : ℕ) (R : ℝ), 0 < K ∧ 0 < R ∧
      ∀ (α : ℕ → ℕ → ℕ), PolynomialIn α →
      PolynomialIn (work d K α (fun n _ => n+2)) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L m : ℕ), 1 ≤ L → ∀ (γ ε : ℝ),
      ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 → 1 ≤ ε*m →
      Sufficient R (L*L) γ ε →
      ∀ (V : Site L → Gate Qubit) (z : Ensemble σ L d → Raw σ L d)
        (q : Dyad) (v : Site L → RawBasis) (l : ℕ) (e : Fin l ⊕ Fin l ≃ Site L),
      let A := α (L*L) (3*m)
      let f := WalshProduct.physicalValue e
      Measurable z →
      (∀ S, EffectTableDepolarizing.Supplied (embed S) γ V A (3*m) (z S) q v) →
      Estimate (fun _ => depolarizingChannel γ h0 h1) V (DepolRun A K (3*m) z q v)
        f (signOracle e) (EffectTableDepolarizing.totalBudget d K A (L*L) (3*m)) (L*L+2) ε ∧
      (∀ x, WalshProduct.Executes (WalshProduct.paired e x)
        (WalshProduct.parity (WalshProduct.paired e x)) (L*L)) ∧
      (∀ {J : Type} [Fintype J] (T : J → Site L → Mat Qubit) {η : ℝ},
        ‖BasisTrace.observable V f - ∑ j, BasisTrace.tensor (T j)‖ ≤ η →
        (1 - η^2) * (2^l : ℝ) ≤ Fintype.card J) := by
  obtain ⟨K,R,hk,hr,H⟩ := global_observable hd
  refine ⟨K,R,hk,hr,?_⟩
  intro α hα
  obtain ⟨hc,hh⟩ := H α _ hα (PolynomialIn.sites.add (PolynomialIn.const 2))
  refine ⟨hc,?_⟩
  intro σ hσ L m hL γ ε h0 h1 he he' hm hz V z q v l e A f hmeas hs
  have hcard : L*L = 2*l := by
    simpa [Site,two_mul] using (Fintype.card_congr e).symm
  refine ⟨hh hσ L m hL γ ε h0 h1 he he' hm hz V z q v f (signOracle e)
    hmeas hs (WalshProduct.physical_value_bound e) ?_,?_,
    fun T _ h => WalshProduct.physical_product_lower e V T h⟩
  · change ResponseFits _ _ (L*L+2) _
    exact (congrArg (fun n => ResponseFits f (signOracle e) (n+2)
      (precision (L*L) (3*m))) hcard).mpr (sign_fits e _)
  · intro x
    rw [hcard]
    exact (WalshProduct.physical_evaluate e x).1

/-- Local service allowance at the chosen repetition and precision
schedule. This includes adapting the words and multiplying the factors. -/
def evaluatorBudget (β : ℕ → ℕ → ℕ) (n m : ℕ) :=
  productBudget (β n m) n (precision n m + 1)

theorem evaluatorBudget_polynomial {β : ℕ → ℕ → ℕ} (hb : PolynomialIn β) :
    PolynomialIn (evaluatorBudget β) :=
  productBudget_polynomial hb
    (ObservableCost.precision_polynomial.add (PolynomialIn.const 1))

/-- The estimator is compared directly with the trace of the quantum
product operator. No oracle for the value of the whole product is used. -/
theorem article_product (hd : 550 ≤ d) :
    ∃ (K : ℕ) (R : ℝ), 0 < K ∧ 0 < R ∧
      ∀ (α β : ℕ → ℕ → ℕ), PolynomialIn α → PolynomialIn β →
      PolynomialIn (work d K α (evaluatorBudget β)) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L m : ℕ), 1 ≤ L → ∀ (γ ε : ℝ),
      ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 → 1 ≤ ε*m →
      Sufficient R (L*L) γ ε →
      ∀ (T : Site L → Mat Qubit) (h : ∀ i, (T i).IsHermitian)
        (z : Ensemble σ L d → Raw σ L d) (q : Dyad) (v : Site L → RawBasis)
        (g : Site L → ℕ → Bool → Dyad × ℕ),
      let e : Fin (L*L) ≃ Site L := finProdFinEquiv.symm
      let n := L*L
      let A := α n (3*m)
      let B := β n (3*m)
      let G := evaluatorBudget β n (3*m)
      let V := WalshProduct.spectralBasis h
      let run := DepolRun A K (3*m) z q v
      let E := fun S => productMAE e (fun _ => depolarizingChannel γ h0 h1)
        (state σ L d (embed S)) (run S) T g (3*m) B
      Measurable z →
      (∀ S, EffectTableDepolarizing.Supplied (embed S) γ V A (3*m) (z S) q v) →
      (∀ i, ‖T i‖ ≤ 1) →
      (∀ i, ResponseFits (fun j => (h i).eigenvalues (boolToQubit j))
        (g i) B (precision n (3*m)+1+n)) →
      (∀ S (r : Fin (repetitions (3*m)) → EffectSampler.Tape L (3*m)),
        (scheduled n (3*m) G (run S) (productOracle e B g) r).2 ≤
          work d K α (evaluatorBudget β) n m) ∧
      Integrable E (productHaar (Index σ L d)) ∧
      (∫ S, E S ∂productHaar (Index σ L d)) ≤ ε := by
  obtain ⟨K,R,hk,hr,H⟩ := global_observable hd
  refine ⟨K,R,hk,hr,?_⟩
  intro α β hα hβ
  obtain ⟨hc,hh⟩ := H α (evaluatorBudget β) hα (evaluatorBudget_polynomial hβ)
  refine ⟨hc,?_⟩
  intro σ hσ L m hL γ ε h0 h1 he he' hm hz T h z q v g e n A B G V run E hmeas hs hf hg
  have hg' : ResponseFits (WalshProduct.productValue h) (productOracle e B g)
      G (precision n (3*m)) :=
    productOracle_fits e
      (fun i j => (WalshProduct.abs_eigenvalue (h i) (boolToQubit j)).trans (hf i)) hg
  have hprog := hh hσ L m hL γ ε h0 h1 he he' hm hz V z q v _
    (productOracle e B g) hmeas hs (WalshProduct.productValue_bound h hf) hg'
  refine ⟨hprog.1, ?_⟩
  simp only [E,productMAE_eq h]
  exact hprog.2

end
end Paper.ObservableProgram
