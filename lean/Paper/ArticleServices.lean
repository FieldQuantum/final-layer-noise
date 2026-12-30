import Paper.ArticleEvaluator
import Paper.ArticleReadout
import Paper.EffectServiceDepolarizingResult

/-! # End-to-end service programs for the readout and observable corollaries -/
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

open Paper.EffectSampler (common Service Effects Tape)
open Paper.EffectTableDepolarizing (Access)
open Paper.BasisTrace (rotated)
open Paper.ArticleEvaluator (Guarantee Evaluation Model estimation)
open Paper.ObservableCost (totalBudget allowance)

variable {T j P k D : ℕ} {N : Site L → QubitChannel} {V : Site L → Gate Qubit}
  {f : (Site L → Bool) → ℝ} {g : Evaluation (Site L → Bool)}

/-- All three programs share a depth-dependent schedule. -/
theorem readout (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      CyclePrecision.OracleGuarantee σ d K Z ∧ EffectSampler.OracleGuarantee σ d K Z ∧
      EffectSampler.Simulation σ d K Z := by
  obtain ⟨K,Z,hk,hZ,H⟩ := sampling hd
  exact ⟨K,Z,hk,hZ,fun {_} hσ => ⟨(H hσ).1.service,(H hσ).2.service,(H hσ).2⟩⟩

theorem service_trace [Nonempty (Site L)] (p : EffectSampler.Simulation σ d K Z)
    (hL : 1 ≤ L) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 1 ≤ ε*m) (hr : Sufficient (3*Z) (L*L) γ ε)
    (o : Ensemble σ L d → Access σ L d) (ho : Access.Regular o)
    (hs : ∀ S, (o S).Model (embed S) γ V T j)
    (hf : ∀ x, |f x| ≤ 1) (hg : Model g (L*L) P k f)
    (htime : ∀ S s, (o S).time K (3*m) s ≤ D) :
    Guarantee (productHaar (Index σ L d)) (fun _ => depolarizingChannel γ h0 h1)
      V (fun S => state σ L d (embed S)) (fun S => (o S).run K (3*m))
      f g (L*L) (3*m) (totalBudget D (allowance P k (L*L) (3*m)) (L*L) (3*m)) ε := by
  have hr' : L = 1 ∨ Sufficient Z (L*L)
      (common (rotated (fun _ => depolarizingChannel γ h0 h1) V)) (ε/3) := by
    rw [depolarizing_minimum]
    exact ObservableProgram.sufficient_third_grid p.rate hL he he' hr
  obtain ⟨hi,ht⟩ := ho.mean (m := 3*m) (K := K) h0 h1 hs
    (fun _ a => admissible p hL (by positivity) (by linarith)
      (ObservableProgram.parameter_third hm) hr' a)
  refine Guarantee.mono (ε := 3*(ε/3)) ?_ le_rfl (by linarith)
  exact estimation _ _ _ _ _ _ (law_measurable _ _) (ho.distribution_measurable hs K _)
    hf (by positivity) (Nat.mul_pos hL hL) (ObservableProgram.reciprocal_third he hm)
    hg hi ht htime

abbrev drawService (o : Service σ L d) (K m : ℕ) (s : Tape L m) :=
  (o.draw K m s,o.time K m s)

theorem service_product [Nonempty (Site L)] (p : EffectSampler.Simulation σ d K Z)
    (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 1 ≤ ε*m) (hr : Sufficient (3*Z) (L*L) (common (rotated N V)) ε)
    (o : Ensemble σ L d → Service σ L d) (ho : Service.Regular o)
    (a : Effects L) (ha : ∀ S, (o S).effects (3*m) = a)
    (hs : ∀ S, (o S).Model (embed S) (rotated N V) T j)
    (hf : ∀ x, |f x| ≤ 1) (hg : Model g (L*L) P k f)
    (htime : ∀ S s, (o S).time K (3*m) s ≤ D) :
    Guarantee (productHaar (Index σ L d)) N
      V (fun S => state σ L d (embed S)) (fun S => drawService (o S) K (3*m))
      f g (L*L) (3*m) (totalBudget D (allowance P k (L*L) (3*m)) (L*L) (3*m)) ε := by
  obtain ⟨hi,ht⟩ := Service.mean (admissible p hL (by positivity) (by linarith)
    (ObservableProgram.parameter_third hm)
    (ObservableProgram.sufficient_third_grid p.rate hL he he' hr) a) ho ha hs
  have hq (x : Site L → Bool) : Measurable (fun S => (o S).distribution K (3*m) x) := by
    simp only [fun S => (hs S).distribution_eq K (3*m),ha]
    exact EffectSampler.law_measurable (ho.transcript _) _ K _ a x
  refine Guarantee.mono (ε := 3*(ε/3)) ?_ le_rfl (by linarith)
  refine estimation _ _ _ _ _ _ (law_measurable _ _) hq hf (by positivity)
    (Nat.mul_pos hL hL) (ObservableProgram.reciprocal_third he hm) hg ?_ ?_ htime
  · simp_rw [BasisTrace.law_eq_hybrid]
    exact hi
  · simp_rw [BasisTrace.law_eq_hybrid]
    exact ht

def workBound (C q P k n m : ℕ) : ℕ :=
  totalBudget (C*(n+3*m+1)^q) (allowance P k n (3*m)) n (3*m)

theorem workBound_poly (C q P k : ℕ) : PolynomialIn (workBound C q P k) :=
  EffectTableSampler.scale_polynomial (ObservableCost.service_polynomial
    (A := fun n m => C*(n+m+1)^q) ⟨C,q,fun _ _ => le_rfl⟩ P k) 3

/-- The physical sampler for a product observable, including the evaluator.
The polynomial is fixed before the circuit size, basis, target function,
accuracy and the service implementations. Each tape element seeds one
independent invocation of the underlying sampler. -/
def TraceProgram (d K : ℕ) (R : ℝ) : Prop :=
  ∀ T j P k : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ), 1 ≤ L → ∀ (γ ε : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 →
    Sufficient R (L*L) γ ε →
    ∀ (V : Site L → Gate Qubit) (o : Ensemble σ L d → Access σ L d)
      (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    Access.Regular o → (∀ S, (o S).Model (embed S) γ V T j) →
    (∀ x, |f x| ≤ 1) → Model g (L*L) P k f →
    let m := ⌈1/ε⌉₊
    Guarantee (productHaar (Index σ L d)) (fun _ => depolarizingChannel γ h0 h1)
      V (fun S => state σ L d (embed S)) (fun S => (o S).run K (3*m))
      f g (L*L) (3*m) (B*(L*L+m+1)^q) ε
def ProductProgram (d K : ℕ) (R : ℝ) : Prop :=
  ∀ T j P k : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ), 1 ≤ L → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ [Nonempty (Site L)] (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
    Sufficient R (L*L) (common (rotated N V)) ε →
    ∀ (a : Effects L) (o : Ensemble σ L d → Service σ L d)
      (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    Service.Regular o → (∀ S, (o S).effects (3*⌈1/ε⌉₊) = a) →
    (∀ S, (o S).Model (embed S) (rotated N V) T j) →
    (∀ x, |f x| ≤ 1) → Model g (L*L) P k f →
    let m := ⌈1/ε⌉₊
    Guarantee (productHaar (Index σ L d)) N
      V (fun S => state σ L d (embed S)) (fun S => drawService (o S) K (3*m))
      f g (L*L) (3*m) (B*(L*L+m+1)^q) ε

/-- A single choice of the sampling constants fixes both executable
estimators, including their evaluation time and independent random tapes. -/
theorem programs_of_simulations (hd : 550 ≤ d)
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d K Z) :
    TraceProgram d K (3*Z) ∧ ProductProgram d K (3*Z) := by
  constructor
  · intro T j P k
    obtain ⟨C,q,hc⟩ := Access.polynomial d K T j (by omega)
    obtain ⟨B,b,hb⟩ := workBound_poly C q P k
    refine ⟨B,b,?_⟩
    intro σ hσ L hL γ ε h0 h1 he he' hr V o f g ho hs hf hg m
    letI : Nonempty (Site L) := ⟨(⟨0,hL⟩,⟨0,hL⟩)⟩
    have hm := (CyclePrecision.inverse_parameter he he').1
    exact (service_trace (H hσ) hL h0 h1 he he' hm hr o ho hs hf hg
      (fun S => hc σ hσ L _ hL _ γ V (o S) (hs S))).mono (hb _ _) le_rfl
  · intro T j P k
    obtain ⟨C,q,hc⟩ := Service.polynomial d K T j (by omega)
    obtain ⟨B,b,hb⟩ := workBound_poly C q P k
    refine ⟨B,b,?_⟩
    intro σ hσ L hL ε he he' _ N V hr a o f g ho ha hs hf hg m
    have hm := (CyclePrecision.inverse_parameter he he').1
    exact (service_product (H hσ) hL he he' hm hr o ho a ha hs hf hg
      (fun S => hc σ hσ L _ hL _ _ (o S) (hs S))).mono (hb _ _) le_rfl

theorem product_basis (hd : 550 ≤ d) :
    ∃ (K : ℕ) (R : ℝ), 0 < K ∧ 0 < R ∧ TraceProgram d K R ∧ ProductProgram d K R := by
  obtain ⟨K,Z,hk,hZ,H⟩ := sampling hd
  exact ⟨K,3*Z,hk,by positivity,programs_of_simulations hd (fun {_} hσ => (H hσ).2)⟩

end
end Paper.Article
