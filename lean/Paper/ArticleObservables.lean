import Paper.ArticleSampling
import Paper.ObservableProgramScheduled
import Paper.ObservableProgramRate
import Paper.EffectTableDepolarizingCost
import Paper.BasisTraceDepolarizing

/-! # Sampling a product basis and estimating its diagonal observables -/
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

open Paper.EffectSampler (common Tape Effects)
open Paper.ObservableCost (ResponseFits precision repetitions scheduled totalBudget)
open Paper.ObservableProgram (scheduledMAE)
open Paper.BasisTrace (rotated)
open Paper.OracleInput (Dyad)

abbrev Evaluator (L : ℕ) := ℕ → (Site L → Bool) → Dyad × ℕ
abbrev Draw (σ : ℕ → Fin 4) (L d m : ℕ) :=
  Ensemble σ L d → Tape L m → (Site L → Bool) × ℕ

variable {N : Site L → QubitChannel} {V : Site L → Gate Qubit}
    {z : Ensemble σ L d → Raw σ L d} {a : Effects L}
    {f : (Site L → Bool) → ℝ} {g : Evaluator L}

def Estimate (N : Site L → QubitChannel) (V : Site L → Gate Qubit) (run : Draw σ L d m)
    (f : (Site L → Bool) → ℝ) (g : Evaluator L) (A B : ℕ) (ε : ℝ) : Prop :=
  let E := fun S => scheduledMAE N V (state σ L d (embed S)) (run S) f g (L*L) m B
  (∀ S (r : Fin (repetitions m) → Tape L m),
    (scheduled (L*L) m B (run S) g r).2 ≤ totalBudget A B (L*L) m) ∧
    Integrable E (productHaar (Index σ L d)) ∧
    (∫ S, E S ∂productHaar (Index σ L d)) ≤ ε

theorem Estimate.mono {run : Draw σ L d m} {δ : ℝ}
    (h : Estimate N V run f g A B ε) (hle : ε ≤ δ) :
    Estimate N V run f g A B δ := ⟨h.1,h.2.1,h.2.2.trans hle⟩

theorem law_measurable (N : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (x : Site L → Bool) :
    Measurable (fun S : Ensemble σ L d => BasisTrace.law N V (state σ L d (embed S)) x) := by
  simp_rw [BasisTrace.law_eq_hybrid]
  exact EffectSampler.target_measurable _ _

theorem from_draws {D : ℕ} (run : Draw σ L d m)
    (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h : EffectSampler.Meets σ L d K A m (rotated N V) a ε)
    (hz : Measurable z)
    (hs : ∀ S, EffectSampler.Supplied (embed S) (rotated N V) A m (z S) a)
    (hQ : ∀ S, ObservableProgram.law (fun r => (run S r).1) =
      EffectSampler.law A K m (z S) a)
    (htime : ∀ S r, (run S r).2 ≤ D)
    (hf : ∀ x, |f x| ≤ 1) (hg : ResponseFits f g B (precision (L*L) m)) :
    Estimate N V run f g D B (3*ε) := by
  obtain ⟨hi,ht⟩ := h.mean hz hs
  have hm' : 1/ε ≤ (m:ℝ) := (div_le_iff₀ he).mpr (by rwa [mul_comm])
  refine ObservableProgram.scheduled_estimation N V (fun S => state σ L d (embed S))
    run f g (law_measurable N V) ?_ hf he (Nat.mul_pos hL hL) hm' hg ?_ ?_ htime
  · simp_rw [hQ]
    exact EffectSampler.law_measurable hz A K m a
  · simp_rw [BasisTrace.law_eq_hybrid,hQ]
    exact hi
  · simp_rw [BasisTrace.law_eq_hybrid,hQ]
    exact ht

theorem basis [Nonempty (Site L)] (p : EffectSampler.Simulation σ d K Z)
    (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hm : 1 ≤ ε*m)
    (hr : L = 1 ∨ Sufficient Z (L*L) (common (rotated N V)) ε)
    (hz : Measurable z)
    (hs : ∀ S, EffectSampler.Supplied (embed S) (rotated N V) A m (z S) a)
    (hf : ∀ x, |f x| ≤ 1) (hg : ResponseFits f g B (precision (L*L) m)) :
    Estimate N V (fun S => EffectSampler.program A K m (z S) a)
      f g (EffectSampler.budget d K A (L*L) m) B (3*ε) :=
  from_draws _ hL he hm (admissible p hL he he' hm hr a) hz hs (fun _ => rfl)
    (fun S => p.cost hL (hs S)) hf hg

theorem minimum_rate [Nonempty (Site L)] (h : ∀ i, gammaEff (N i) = γ) :
    common N = γ := by
  obtain ⟨i⟩ := ‹Nonempty (Site L)›
  exact le_antisymm ((EffectSampler.common_le N i).trans (h i).le)
    (le_inf' _ _ fun j _ => (h j).ge)

theorem depolarizing_minimum [Nonempty (Site L)] (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : Site L → Gate Qubit) :
    common (rotated (fun _ => depolarizingChannel γ h0 h1) V) = γ :=
  minimum_rate fun i => BasisTrace.gammaEff_depolarizing h0 h1 (V i)

abbrev DepolRun (A K m : ℕ) (z : Ensemble σ L d → Raw σ L d) (q : Dyad)
    (v : Site L → EffectTableDepolarizing.RawBasis) : Draw σ L d m :=
  fun S => EffectTableDepolarizing.program A K m (z S) q v

open Paper.EffectTableDepolarizing (RawBasis table allowance)
variable {q : Dyad} {v : Site L → RawBasis}

theorem depolarizing_estimate [Nonempty (Site L)] (p : EffectSampler.Simulation σ d K Z)
    (hL : 1 ≤ L) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) (hm : 1 ≤ ε*m)
    (hr : L = 1 ∨ Sufficient Z (L*L) γ ε)
    (hz : Measurable z)
    (hs : ∀ S, EffectTableDepolarizing.Supplied (embed S) γ V A m (z S) q v)
    (hf : ∀ x, |f x| ≤ 1) (hg : ResponseFits f g B (precision (L*L) m)) :
    Estimate (fun _ => depolarizingChannel γ h0 h1) V (DepolRun A K m z q v)
      f g (EffectTableDepolarizing.totalBudget d K A (L*L) m) B (3*ε) := by
  let r := EffectTableDepolarizing.precision (L*L) m
  let b := allowance A r
  let a' := (table A r q v).1
  have hr' : L = 1 ∨ Sufficient Z (L*L)
      (common (rotated (fun _ => depolarizingChannel γ h0 h1) V)) ε := by
    rw [depolarizing_minimum]
    exact hr
  exact from_draws (DepolRun A K m z q v) hL he hm
    (admissible (A := b) p hL he he' hm hr' a') hz (fun S => (hs S).supplied)
    (fun _ => rfl) (fun S => EffectTableDepolarizing.program_cost p.cyclic hL p.depth (hs S) K)
    hf hg
theorem corollary [Nonempty (Site L)] (p : EffectSampler.Simulation σ d K Z)
    (hL : 1 ≤ L) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) (hm : 1 ≤ ε*m)
    (hr : Sufficient (3*Z) (L*L) γ ε)
    (hz : Measurable z)
    (hs : ∀ S, EffectTableDepolarizing.Supplied (embed S) γ V A (3*m) (z S) q v)
    (hf : ∀ x, |f x| ≤ 1) (hg : ResponseFits f g B (precision (L*L) (3*m))) :
    Estimate (fun _ => depolarizingChannel γ h0 h1) V (DepolRun A K (3*m) z q v)
      f g (EffectTableDepolarizing.totalBudget d K A (L*L) (3*m)) B ε := by
  refine Estimate.mono (ε := 3*(ε/3)) ?_ (by linarith)
  exact depolarizing_estimate p hL h0 h1 (by positivity) (by linarith)
    (ObservableProgram.parameter_third hm)
    (ObservableProgram.sufficient_third_grid p.rate hL he he' hr) hz hs hf hg

variable {α β : ℕ → ℕ → ℕ}

def work (d K : ℕ) (α β : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  totalBudget (EffectTableDepolarizing.totalBudget d K (α n (3*m)) n (3*m))
    (β n (3*m)) n (3*m)

theorem work_polynomial (d K : ℕ) (ha : PolynomialIn α) (hb : PolynomialIn β) :
    PolynomialIn (work d K α β) :=
  EffectTableSampler.scale_polynomial
    (ObservableCost.total_polynomial (EffectTableDepolarizing.totalBudget_polynomial d K ha) hb) 3

theorem general_polynomial (d K : ℕ) (ha : PolynomialIn α) (hb : PolynomialIn β) :
    PolynomialIn (fun n m => totalBudget (EffectSampler.budget d K (α n m) n m)
      (β n m) n m) :=
  ObservableCost.total_polynomial (EffectSampler.budget_polynomial d K ha) hb

/-- Main-text Corollary 3. Polynomial limits on both oracle services
give a uniform polynomial time bound. The circuit, basis, observable
and admissible replies are all quantified after the algorithm parameters. -/
theorem global_observable (hd : 550 ≤ d) :
    ∃ (K : ℕ) (R : ℝ), 0 < K ∧ 0 < R ∧
      ∀ (α β : ℕ → ℕ → ℕ), PolynomialIn α → PolynomialIn β →
      PolynomialIn (work d K α β) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L m : ℕ), 1 ≤ L → ∀ (γ ε : ℝ),
      ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 → 1 ≤ ε*m →
      Sufficient R (L*L) γ ε →
      ∀ (V : Site L → Gate Qubit) (z : Ensemble σ L d → Raw σ L d)
        (q : Dyad) (v : Site L → RawBasis) (f : (Site L → Bool) → ℝ) (g : Evaluator L),
      let A := α (L*L) (3*m)
      let B := β (L*L) (3*m)
      Measurable z →
      (∀ S, EffectTableDepolarizing.Supplied (embed S) γ V A (3*m) (z S) q v) →
      (∀ x, |f x| ≤ 1) → ResponseFits f g B (precision (L*L) (3*m)) →
      Estimate (fun _ => depolarizingChannel γ h0 h1) V (DepolRun A K (3*m) z q v)
        f g (EffectTableDepolarizing.totalBudget d K A (L*L) (3*m)) B ε := by
  obtain ⟨K,Z,hk,hZ,H⟩ := sampling hd
  refine ⟨K,3*Z,hk,by positivity,fun _ _ ha hb => ⟨work_polynomial _ _ ha hb,?_⟩⟩
  intro σ hσ L m hL γ ε h0 h1 he he' hm hr V z q v f g A B hz hs hf hg
  letI : Nonempty (Site L) := ⟨(⟨0,hL⟩,⟨0,hL⟩)⟩
  exact corollary (H hσ).2 hL h0 h1 he he' hm hr hz hs hf hg

end
end Paper.Article
