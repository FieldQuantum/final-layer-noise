import Paper.NewObservableBudget

/-!
# The arXiv product-basis proposition and the global observable corollary

The basis, channels, observable and dyadic effect data do not depend on
the random circuit. A draw is used both for sampling and as the random
input to the rational estimator. The tolerance scan and the factor of
three are charged in the per-tape bounds.
-/
set_option autoImplicit false
namespace Paper.NewObservable
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (productHaar embed)
open Paper.EffectSampler (Service Effects common)
open Paper.BasisTrace (rotated)
open Paper.EffectTableDepolarizing (Access)
open Paper.ArticleEvaluator (Evaluation Model)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ObservableCost (repetitions)
noncomputable section

/-- The heterogeneous channel case in SM lines 1936–1945.
The first error is for one draw. The second is the mean absolute
error of the rational estimate using independent seeds for that draw. -/
def Sampling (d K : ℕ) (Z : ℝ) : Prop :=
  ∀ T j P k : ℕ, ∃ C q B u : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ), 1 ≤ L → ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
    ∀ [Nonempty (Site L)] (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
    Z * log (2/ε) / ↑(L*L) ≤ common (rotated N V) →
    ∀ (o : Ensemble σ L d → Service σ L d) (bits : ℕ → Bool) (hb : Represents bits ε),
    let r := AccuracyInput.read bits (first_exists hb he)
    let m := r.1
    let n := L*L
    Service.Regular o → (∀ S, (o S).effects m = (o 1).effects m) →
    (∀ S, (o S).Model (embed S) (rotated N V) T j) →
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    let err := fun S => tv (BasisTrace.law N V (ψ S)) ((o S).distribution K m)
    (m:ℝ) ≤ 2/ε ∧
    (∀ S s, (r.2:ℝ) + (o S).time K m s ≤ bound n C q ε) ∧
    Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε ∧
    ⌈4/ε^2⌉₊ ≤ repetitions m ∧
    ∀ (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    (∀ x, |f x| ≤ 1) → Model g n P k f →
    Evaluated μ N V ψ (fun S => Article.drawService (o S) K m)
      f g n m m r.2 B u ε (3*ε)

/-- Main-text lines 345–347 and SM line 2039. Either the main-text
hypothesis or the size-independent loss condition suffices.
The comparison with the noisy state uses the requested product basis. -/
def Estimating (d K : ℕ) (R : ℝ) : Prop :=
  ∀ T j P k : ℕ, ∃ B u : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ), 1 ≤ L → ∀ (γ ε : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (he : 0 < ε), ε ≤ 1 →
    (R * log (↑(L*L)/ε) / ↑(L*L) ≤ γ ∨ R * log (2/ε) / ↑(L*L) ≤ γ) →
    ∀ (V : Site L → Gate Qubit) (o : Ensemble σ L d → Access σ L d)
      (bits : ℕ → Bool) (hb : Represents bits ε),
    Access.Regular o → (∀ S, (o S).Model (embed S) γ V T j) →
    let r := AccuracyInput.read bits (first_exists hb he)
    let m := r.1
    let n := L*L
    let h := triple m
    let N := fun _ : Site L => depolarizingChannel γ h0 h1
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    let err := fun S => tv (BasisTrace.law N V (ψ S)) ((o S).distribution K h.1)
    (h.1:ℝ) ≤ 6/ε ∧
    Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε/3 ∧
    ⌈4/(ε/3)^2⌉₊ ≤ repetitions h.1 ∧
    ∀ (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    (∀ x, |f x| ≤ 1) → Model g n P k f →
    Evaluated μ N V ψ (fun S => (o S).run K h.1)
      f g n m h.1 (r.2+h.2) B u ε ε

variable {d K : ℕ} {Z R : ℝ}

theorem sampling_of_simulations (hd : 550 ≤ d)
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d K Z) :
    Sampling d K Z := by
  intro T j P k
  obtain ⟨C,q,hc⟩ := Service.polynomial d K T j (by omega)
  obtain ⟨B,u,hu⟩ := ObservableCost.service_polynomial
    (A := fun n m => C*(n+m+1)^q) ⟨C,q,fun _ _ => le_rfl⟩ P k
  refine ⟨C,q,B,u,?_⟩
  intro σ hσ L hL ε he he' _ N V hr o bits hb r m n ho ha hs μ ψ err
  obtain ⟨hm,hm',_,ht⟩ := AccuracyInput.budget hb he (first_exists hb he)
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hwork := fun S => hc σ hσ L m hL _ _ (o S) (hs S)
  have hscan : r.2 ≤ 40*(m+1)^2 + 128*(m+3)^2 := ht.trans (Nat.le_add_right _ _)
  have htv : Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε := by
    simp only [err,ψ,BasisTrace.law_eq_hybrid]
    exact ((H hσ).service_expected hL he he' hm (Or.inl ((rate_iff hn).mp hr)) ho ha hs).2
  have hq (x : Site L → Bool) : Measurable (fun S => (o S).distribution K m x) := by
    simp only [fun S => (hs S).distribution_eq K m,ha]
    exact EffectSampler.law_measurable (ho.transcript _) _ K _ _ x
  have hrec : 1/ε ≤ (m:ℝ) := (div_le_iff₀ he).mpr (by rwa [mul_comm])
  refine ⟨hm',fun S s => bound_of_budget hm' hscan (hwork S s),htv.1,htv.2,
    ObservableCost.repetitions_ceil_le he hrec,?_⟩
  intro f g hf hg
  refine evaluated hm' hscan (ArticleEvaluator.Guarantee.mono ?_ (hu _ _) le_rfl)
  exact ArticleEvaluator.estimation _ _ _ _ _ _ (Article.law_measurable N V) hq hf he
    hn hrec hg htv.1 htv.2 hwork

theorem estimating_of_simulations (hd : 550 ≤ d)
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d K Z)
    (hR : 3*Z ≤ R) : Estimating d K R := by
  intro T j P k
  obtain ⟨C,q,hc⟩ := Access.polynomial d K T j (by omega)
  obtain ⟨B,u,hu⟩ := Article.workBound_poly C q P k
  refine ⟨B,u,?_⟩
  intro σ hσ L hL γ ε h0 h1 he he' hr V o bits hb ho hs r m n
  letI : Nonempty (Site L) := ⟨(⟨0,hL⟩,⟨0,hL⟩)⟩
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  obtain ⟨hm,hm',_,ht⟩ := AccuracyInput.budget hb he (first_exists hb he)
  change (m:ℝ) ≤ 2/ε at hm'
  have hrate : CyclePrecision.Sufficient (3*Z) n γ ε :=
    sufficient_mono hn he he' hR (hr.elim Or.inr (fun h => Or.inl ((rate_iff hn).mp h)))
  have t := triple_spec m
  have hscan : r.2 + (triple m).2 ≤ 40*(m+1)^2 + 128*(m+3)^2 := Nat.add_le_add ht t.2
  have htrace : L = 1 ∨ CyclePrecision.Sufficient Z n
      (common (rotated (fun _ => depolarizingChannel γ h0 h1) V)) (ε/3) := by
    rw [Article.depolarizing_minimum]
    exact ObservableProgram.sufficient_third_grid (H hσ).rate hL he he' hrate
  have hthird : 0 < ε/3 := by positivity
  have htv := ho.mean (m := 3*m) (K := K) h0 h1 hs
    (fun _ a => Article.admissible (H hσ) hL hthird (by linarith)
      (ObservableProgram.parameter_third hm) htrace a)
  have hmax : ((3*m:ℕ):ℝ) ≤ 6/ε := by
    push_cast
    linarith [show 6/ε = 3*(2/ε) by ring]
  dsimp only
  rw [t.1]
  refine ⟨hmax, htv.1, htv.2, ObservableCost.repetitions_ceil_le hthird
    (ObservableProgram.reciprocal_third he hm), ?_⟩
  intro f g hf hg
  refine evaluated hm' hscan (ArticleEvaluator.Guarantee.mono ?_ (hu n m) le_rfl)
  exact Article.service_trace (H hσ) hL h0 h1 he he' hm hrate o ho hs hf hg
    (fun S => hc σ hσ L _ hL _ γ V (o S) (hs S))

theorem of_simulations (hd : 550 ≤ d)
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d K Z) :
    Sampling d K Z ∧ Estimating d K (3*Z) :=
  ⟨sampling_of_simulations hd H,estimating_of_simulations hd H le_rfl⟩

/-- One schedule for sampling and estimation. The coefficient may be
increased in both main-text results without choosing the algorithms anew. -/
theorem joint (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ Sampling d K Z ∧
      ∀ R ≥ 3*Z, Article.BinaryGuarantee d K R ∧ Estimating d K R := by
  obtain ⟨K,Z,hk,hz,H⟩ := Article.sampling hd
  have h := fun {σ : ℕ → Fin 4} (hσ : Cyclic σ) => (H hσ).2
  refine ⟨K,Z,hk,hz,sampling_of_simulations hd h,?_⟩
  intro R hR
  exact ⟨binary_mono (Article.binary_of_simulation (fun {_} hσ => (H hσ).1))
    (by linarith),estimating_of_simulations hd h hR⟩

end
end Paper.NewObservable
