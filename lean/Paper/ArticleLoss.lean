import Paper.ArticleSampling
import Paper.CyclePrecisionWitness
import Paper.ReviewS8squareComparison

/-!
# Loss budgets in the main theorem and abstract

The exponents and the target accuracy are quantified after the two
depth constants. In addition to the universal service statement we
give a measurable admissible reply family and its actual mean error.
This last specialization witnesses consistency of the access model.
-/

set_option autoImplicit false
namespace Paper.Article
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Raw Sufficient)
open Paper.CycleColumns (PolynomialIn)
variable {σ : ℕ → Fin 4} {L d K m A B : ℕ} {γ ε Z : ℝ}
noncomputable section

open Filter Topology
open Paper.SquareFar (admissibleRate)
open Paper.CyclePrecision (OracleGuarantee Service)

/-- A nonempty experiment using a measurable choice of dyadic replies. -/
def Witnessed (σ : ℕ → Fin 4) (L d K : ℕ) (γ ε : ℝ) : Prop :=
  ∃ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (o : Ensemble σ L d → Service σ L d),
    Service.Regular o ∧ (∀ S, (o S).Model (embed S) γ 16 1) ∧
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed S)))
      ((o S).distribution K ⌈1/ε⌉₊)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε

theorem witness (H : OracleGuarantee σ d K Z) (hL : 1 ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : Sufficient Z (L*L) γ ε) : Witnessed σ L d K γ ε := by
  obtain ⟨_,_,hp⟩ := H 16 1
  obtain ⟨o,hr,ho⟩ := Service.exists_regular σ L d hg hg'
  exact ⟨hg,hg',o,hr,ho,(hp L _ _ hL he he' h hg hg').2.2.2.2 o hr ho⟩

def ConstantExperiment (d K : ℕ) (Z : ℝ) : Prop :=
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let a := Z * log (2/ε)
      0 < a ∧ Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ {L : ℕ}, a ≤ (↑(L*L):ℝ) →
      let γ := a / (↑(L*L):ℝ)
      (∑ S : Finset (Site L), maskWeight γ S * (S.card:ℝ)) = a ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Witnessed σ L d K γ ε

theorem constant_of_oracle
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → OracleGuarantee σ d K Z) (hZ : 0 < Z) :
    ConstantExperiment d K Z := by
  intro e he he' a
  have ha : 0 < a := mul_pos hZ (log_pos ((lt_div_iff₀ he).mpr (by linarith)))
  refine ⟨ha,tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
  intro L hn γ
  have hp := ha.trans_le hn
  have hL : 1 ≤ L := by
    by_contra! h
    simp [show L = 0 by omega] at hp
  have heq : (↑(L*L):ℝ) * γ = a := mul_div_cancel₀ a hp.ne'
  constructor
  · rw [OracleInput.mask_mean,show Fintype.card (Site L) = L*L by simp [Site],heq]
  · exact fun {_} hσ => witness (H hσ) hL he he' (div_nonneg ha.le hp.le)
      ((div_le_one hp).mpr hn) (Or.inl heq.ge)

theorem constant_mean (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → OracleGuarantee σ d K Z) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let a := Z * log (2/ε)
      0 < a ∧ Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ {L : ℕ}, a ≤ (↑(L*L):ℝ) →
      let γ := a / (↑(L*L):ℝ)
      (∑ S : Finset (Site L), maskWeight γ S * (S.card:ℝ)) = a ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Witnessed σ L d K γ ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := main hd
  exact ⟨K,Z,hK,hZ,H,constant_of_oracle H hZ⟩

theorem inverse_accuracy (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → OracleGuarantee σ d K Z) ∧
      ∀ a : ℝ, 0 < a →
      let A := Z*(1+a)
      Tendsto (fun n => (admissibleRate A n : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ L : ℕ in atTop,
      let n := (↑(L*L):ℝ)
      let ε := n^(-a)
      let γ := (admissibleRate A (L*L) : ℝ)
      γ = Z * log (n/ε) / n ∧
      (∑ S : Finset (Site L), maskWeight γ S * (S.card:ℝ)) = Z*(1+a)*log n ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Witnessed σ L d K γ ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := main hd
  refine ⟨K,Z,hK,hZ,H,?_⟩
  intro a ha A
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨ReviewS8square.rate_vanishes hA,?_⟩
  filter_upwards [eventually_ge_atTop 1,ReviewS8square.rate_at_size hA,
    ReviewS8square.mean_lost_count hA] with L hL hr hc
  intro n ε γ
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Nat.mul_pos hL hL
  have hp := zero_lt_one.trans_le hn
  have he : 0 < ε := by unfold ε; positivity
  have he' := rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr ha.le)
  have hg : γ = Z * log (n/ε) / n := by
    change γ = A * (log n/n) at hr
    rw [hr, log_div hp.ne' he.ne']
    unfold ε A
    rw [log_rpow hp]
    ring
  exact ⟨hg,hc,fun {_} hσ => witness (H hσ) hL he he'
    (admissibleRate A _).property.1 (admissibleRate A _).property.2 (Or.inr hg.ge)⟩

end
end Paper.Article
