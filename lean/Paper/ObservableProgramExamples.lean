import Paper.ObservableProgramService
import Paper.ArticleServices

/-!
# Instantiations of the complete observable program

For the spin and pair parities the basis service is constant.
The Hermitian product example uses a product basis service and
only two local eigenvalue services per site.
-/
set_option autoImplicit false
namespace Paper.ObservableProgram
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.Article Paper.ArticleEvaluator
open Paper.CyclePrecision (Service Ensemble Sufficient)
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectTableDepolarizing (BasisService Access)
open scoped Matrix.L2OpNorm
variable {σ : ℕ → Fin 4} {L d T j : ℕ} {γ : ℝ}

def constantBasis : BasisService := fun i q _ =>
  ⟨(if i = 0 ∧ q = false then 1 else 0,0),1,4⟩

def direct (o : Service σ L d) : Access σ L d := ⟨o,fun _ => constantBasis⟩

theorem direct_model {U : Gates σ L d} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {o : Service σ L d} (ho : o.Model U γ T j) :
    (direct o).Model U γ (fun _ => 1) (T+4) j := by
  have hs (p : ℕ) : T*(L*L+p+1)^j ≤ (T+4)*(L*L+p+1)^j :=
    Nat.mul_le_mul_right _ (by omega)
  have hc (p : ℕ) : 4 ≤ (T+4)*(L*L+p+1)^j := by
    exact (show 4 ≤ T+4 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨h0,h1,⟨fun _ _ _ p => (ho.re _ _ _ _).within (hs p),
    fun _ _ _ p => (ho.im _ _ _ _).within (hs p),
    fun p => (ho.noise _).within (hs p)⟩,?_,?_⟩
  all_goals
    intro i a p
    apply CyclePrecision.Reply.Certified.within _ (hc p)
    constructor
    · change OracleInput.Valid p _ (constantBasis a _ p).data
      have e : (1 : Gate Qubit).val = (1 : Mat Qubit) := rfl
      simp [e,Matrix.one_apply,constantBasis,OracleInput.Valid,OracleInput.value,
        apply_ite Complex.re,apply_ite Complex.im,apply_ite Int.cast,eq_comm]
    · simp only [direct,constantBasis, OracleInput.Encoded]
      split <;> decide
    · exact (by decide : 1 ≤ 4)
    · exact le_rfl

theorem direct_regular {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hr : ∀ p S X, ((o S).rate p).data = ((o X).rate p).data) :
    Access.Regular (fun S => direct (o S)) :=
  ⟨⟨ho.entries⟩,hr,fun _ _ _ _ _ _ => rfl⟩

noncomputable section

theorem both_signs (hd : 550 ≤ d) :
    ∃ (K : ℕ) (R : ℝ), 0 < K ∧ 0 < R ∧
    ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ), 1 ≤ L → ∀ (γ ε : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 →
      Sufficient R (L*L) γ ε → ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ p S X, ((o S).rate p).data = ((o X).rate p).data) →
      (∀ S, (o S).Model (embed S) γ T j) →
      let m := ⌈1/ε⌉₊
      let E := Guarantee (productHaar (Index σ L d)) (fun _ => depolarizingChannel γ h0 h1)
        (fun _ => 1) (fun S => state σ L d (embed S))
        (fun S => (direct (o S)).run K (3*m))
      E WalshProduct.spinValue (spinEvaluation finProdFinEquiv.symm)
        (L*L) (3*m) (B*(L*L+m+1)^q) ε ∧
      (∀ {l : ℕ} (e : Fin l ⊕ Fin l ≃ Site L),
        E (WalshProduct.physicalValue e) (signEvaluation e)
          (L*L) (3*m) (B*(L*L+m+1)^q) ε) := by
  obtain ⟨K,R,hK,hR,H,_⟩ := product_basis hd
  refine ⟨K,R,hK,hR,?_⟩
  intro T j
  obtain ⟨B,q,h⟩ := H (T+4) j 2 1
  refine ⟨B,q,?_⟩
  intro σ hσ L hL γ ε h0 h1 he he' hz o ho hr hs m E
  have hw := h hσ L hL γ ε h0 h1 he he' hz (fun _ => 1) (fun S => direct (o S))
  refine ⟨hw _ _ (direct_regular ho hr) (fun S => direct_model h0 h1 (hs S))
    (fun x => by simp [WalshProduct.spinValue,abs_pow]) (spin_model _).1, ?_⟩
  intro l e
  exact hw _ _ (direct_regular ho hr) (fun S => direct_model h0 h1 (hs S))
    (WalshProduct.physical_value_bound e)
    (sign_model e (by simpa [Site,two_mul] using (Fintype.card_congr e).symm))

theorem hermitian_factors (hd : 550 ≤ d) :
    ∃ (K : ℕ) (R : ℝ), 0 < K ∧ 0 < R ∧
    ∀ T j P k : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ), 1 ≤ L → ∀ (γ ε : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 →
      Sufficient R (L*L) γ ε →
      ∀ (A : Site L → Mat Qubit) (h : ∀ i, (A i).IsHermitian),
      (∀ i, ‖A i‖ ≤ 1) →
      ∀ (o : Ensemble σ L d → Access σ L d) (g : Site L → Evaluation Bool),
      let V := WalshProduct.spectralBasis h
      Access.Regular o → (∀ S, (o S).Model (embed S) γ V T j) →
      (∀ i, Model (g i) (L*L) P k (fun b => (h i).eigenvalues (boolToQubit b))) →
      let m := ⌈1/ε⌉₊
      BasisTrace.observable V (WalshProduct.productValue h) = BasisTrace.tensor A ∧
      Guarantee (productHaar (Index σ L d)) (fun _ => depolarizingChannel γ h0 h1)
        V (fun S => state σ L d (embed S)) (fun S => (o S).run K (3*m))
        (WalshProduct.productValue h) (productEvaluation finProdFinEquiv.symm g)
          (L*L) (3*m) (B*(L*L+m+1)^q) ε := by
  obtain ⟨K,R,hK,hR,H,_⟩ := product_basis hd
  refine ⟨K,R,hK,hR,?_⟩
  intro T j P k
  obtain ⟨C,a,hc⟩ := spectral_model P k
  obtain ⟨B,q,hb⟩ := H T j C a
  refine ⟨B,q,?_⟩
  intro σ hσ L hL γ ε h0 h1 he he' hz A h ha o g V ho hs hg m
  exact ⟨(WalshProduct.tensor_observable h).symm,
    hb hσ L hL γ ε h0 h1 he he' hz V o _ _ ho hs
      (WalshProduct.productValue_bound h ha) (hc _ h ha hg)⟩

end
end Paper.ObservableProgram
