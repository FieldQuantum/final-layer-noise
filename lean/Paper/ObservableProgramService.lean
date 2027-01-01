import Paper.ArticleEvaluator
import Paper.ObservableProgramWalsh
import Paper.ObservableProgramProduct
import Paper.WalshProductControlled

/-!
# Self-delimiting evaluation for the two S7 observable examples

The values of the pair and spin parities are exact. For a Hermitian
product observable the input services supply only the two eigenvalues
at each site. The product evaluator chooses its own working precision
and adapts replies using their actual lengths.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset Paper.ObservableCost Paper.CycleColumns FinalLayer
open Paper.Circuit Paper.ArticleEvaluator
open Paper.CyclePrecision (Reply)
open scoped Matrix.L2OpNorm

variable {I : Type*} {n m p T j : ℕ}

/-- The only varying bit of the written value is the output sign. -/
def signEvaluation {D : Type} (e : Fin m ⊕ Fin m ≃ D) : Evaluation (D → Bool) :=
  fun p x => ⟨(signOracle e p x).1,1,(signOracle e p x).2⟩

theorem sign_model {D : Type} (e : Fin m ⊕ Fin m ≃ D) (hn : n = 2*m) :
    Model (signEvaluation e) n 2 1 (WalshProduct.physicalValue e) := by
  intro p x
  constructor
  · change OracleInput.Valid _ _ (signOracle e p x).1
    rw [OracleInput.Valid,(sign_service e p x).2.2, sub_self, abs_zero]
    positivity
  · simp only [signEvaluation, signOracle, OracleInput.Encoded]
    split <;> decide
  · simp [signEvaluation,signOracle]
  · simp only [signEvaluation,signOracle,pow_one]
    omega

def spinTape {D : Type} (e : Fin n ≃ D) (x : D → Bool) :=
  WalshProduct.pairs (x ∘ e) (fun _ => true)

def spinEvaluation {D : Type} (e : Fin n ≃ D) : Evaluation (D → Bool) :=
  fun _ x => ⟨(if WalshProduct.parity (spinTape e x) then -1 else 1,0),1,2*n+2⟩

theorem spin_model {D : Type} [Fintype D] (e : Fin n ≃ D) :
    Model (spinEvaluation e) n 2 1 WalshProduct.spinValue ∧
    ∀ x, WalshProduct.Executes (spinTape e x) (WalshProduct.parity (spinTape e x)) (2*n) := by
  refine ⟨?_,fun x => (WalshProduct.evaluate (x ∘ e) (fun _ => true)).1⟩
  intro p x
  have hv : (if WalshProduct.parity (spinTape e x) then (-1:ℝ) else 1) =
      WalshProduct.spinValue x := by
    rw [spinTape,(WalshProduct.evaluate _ _).2,WalshProduct.spinValue,
      ← Equiv.sum_comp e (fun i => (x i).toNat)]
    simp [WalshProduct.value]
  constructor
  · rw [OracleInput.Valid,← hv]
    simp [spinEvaluation,OracleInput.value,apply_ite Int.cast]
  · simp only [spinEvaluation,OracleInput.Encoded]
    split <;> decide
  · simp [spinEvaluation]
  · simp only [spinEvaluation,pow_one]
    omega

def productEvaluation (e : Fin n ≃ I) (g : I → Evaluation Bool) : Evaluation (I → Bool) :=
  fun p x =>
    let a := productSetup n p
    let z := wordProduct a.1.2.2 n (fun i => read (g (e i)) a.1.1 (x (e i)))
    ⟨(z.1,a.1.2.1),a.1.2.2,a.2 + z.2 + 64*(a.1.2.2+1)⟩

def productCost (T j n p : ℕ) := productBudget (T*(n+(p+n+1)+1)^j) n p

theorem productCost_poly (T j : ℕ) : PolynomialIn (productCost T j) := by
  open PolynomialIn in
  exact productBudget_polynomial
    ((const T).mul (((sites.add ((accuracy.add sites).add (const 1))).add (const 1)).pow j))
    accuracy

variable [Fintype I] {g : I → Evaluation Bool} {f : I → Bool → ℝ}

theorem product_certified (e : Fin n ≃ I) (hf : ∀ i b, |f i b| ≤ 1)
    (hg : ∀ i, Model (g i) n T j (f i)) (p : ℕ) (x : I → Bool) :
    (productEvaluation e g p x).Certified p (productCost T j n p) (∏ i, f i (x i)) := by
  let k := p+n
  let B := T*(n+(p+n+1)+1)^j
  let W := productWidth n k
  let r := fun i => read (g (e i)) k (x (e i))
  let q := fun i => response B k (transcript (g (e i))) (x (e i))
  have ht (i : I) : ResponseFits (f i) (transcript (g i)) B k :=
    ⟨fun b => (hg i _ b).valid, fun b => (hg i _ b).lengths, fun b => (hg i _ b).time⟩
  have hw : n*(k+1) < W := by
    unfold W productWidth
    rw [Nat.succ_mul]
    omega
  have hr (i : Fin n) : (r i).1 = (q i).1 ∧ (r i).2 ≤ responseBudget B k :=
    (hg (e i) (k+1) (x (e i))).read_spec k
  have hm (i : Fin n) : (r i).1.natAbs ≤ 2^(k+1) := by
    rw [(hr i).1]
    exact (ht _).magnitude (hf _) _
  obtain ⟨ez,hz,cz⟩ := wordProduct_spec hw r hm (fun i => (hr i).2)
  obtain ⟨ea,ca⟩ := productSetup_spec n p
  simp only [productEvaluation,ea]
  constructor
  · have hv := productOracle_valid e hf ht x
    change OracleInput.Valid p _ ((wordProduct W n r).1,n*k)
    rw [ez]
    simp only [fun i => (hr i).1]
    rw [(productOracle_spec e hf ht x).1] at hv
    exact hv
  · refine ⟨hz.trans_lt (Nat.pow_lt_pow_right (by decide) hw),?_⟩
    exact ((Nat.mul_le_mul_left n (Nat.le_succ k)).trans hw.le).trans_lt Nat.lt_two_pow_self
  · change W ≤ (productSetup n p).2 + (wordProduct W n r).2 + 64*(W+1)
    omega
  · exact Nat.add_le_add (Nat.add_le_add ca cz) le_rfl

theorem product_model (T j : ℕ) :
    ∃ B k : ℕ, ∀ {D : Type} [Fintype D] {n : ℕ} (e : Fin n ≃ D)
        {F : D → Bool → ℝ} {G : D → Evaluation Bool},
      (∀ i b, |F i b| ≤ 1) → (∀ i, Model (G i) n T j (F i)) →
        Model (productEvaluation e G) n B k (fun x => ∏ i, F i (x i)) := by
  obtain ⟨B,k,h⟩ := productCost_poly T j
  refine ⟨B,k,?_⟩
  intro D _ n e F G hf hg p x
  exact (product_certified e hf hg p x).within (h _ _)

theorem spectral_model (T j : ℕ) :
    ∃ B k : ℕ, ∀ {D : Type} [Fintype D] {n : ℕ} (e : Fin n ≃ D)
        {A : D → Mat Qubit} (h : ∀ i, (A i).IsHermitian) {G : D → Evaluation Bool},
      (∀ i, ‖A i‖ ≤ 1) →
      (∀ i, Model (G i) n T j (fun b => (h i).eigenvalues (boolToQubit b))) →
        Model (productEvaluation e G) n B k (WalshProduct.productValue h) := by
  obtain ⟨B,k,hk⟩ := product_model T j
  refine ⟨B,k,?_⟩
  intro D _ n e A h G ha hg
  exact hk e (fun i b => (WalshProduct.abs_eigenvalue (h i) (boolToQubit b)).trans (ha i)) hg

end Paper.ObservableProgram
