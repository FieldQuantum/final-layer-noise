import Paper.NewObservablePhysical

/-!
# S7 with the requested accuracy for general product-basis effects

The heterogeneous proposition budgets 3ε for the mean trace error.
Here the binary input represents the user's tolerance ε itself. The
program triples the integer accuracy request and uses the same charged
draw for the one-string law and for every repetition in the estimator.
Only the local effect replies are fixed across circuit draws.
-/
set_option autoImplicit false
namespace Paper.ReleaseCorollary
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.SpecialUnitary (productHaar embed)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Sufficient)
open Paper.EffectSampler (Service common)
open Paper.BasisTrace (rotated)
open Paper.ArticleEvaluator (Evaluation Model execute Word)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ObservableCost (repetitions)
open Paper.NewObservable (Given minimum triple bound productLaw traceError)
noncomputable section

variable {L d K : ℕ} {Z : ℝ}

/-- The sampling and evaluation programs at a fixed size, schedule and
basis. The hypotheses on replies concern only input digits and their
costs. The error concerns the tensor product of the physical maps.
Both time bounds include scanning ε and multiplying the reciprocal. -/
def AtAccuracy (σ : ℕ → Fin 4) (d K T j P k C q B u : ℕ)
    (Φ : Site L → QMap) (V : Site L → Gate Qubit) (ε : ℝ) : Prop :=
  ∀ (he : 0 < ε) (bits : ℕ → Bool) (hb : Represents bits ε),
    let r := AccuracyInput.read bits (first_exists hb he)
    let m := r.1
    let t := triple m
    let n := L*L
    let cost := r.2+t.2
    ∀ o : Ensemble σ L d → Service σ L d,
    Service.Regular o → (∀ S, (o S).effects t.1 = (o 1).effects t.1) →
    (∀ S, Given (o S) (embed S) Φ V T j) →
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    let err := fun S => tv (productLaw Φ V (ψ S)) ((o S).distribution K t.1)
    (t.1:ℝ) ≤ 6/ε ∧
    (∀ S s, (cost:ℝ) + (o S).time K t.1 s ≤ bound n C q ε) ∧
    Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε/3 ∧
    ⌈4/(ε/3)^2⌉₊ ≤ repetitions t.1 ∧ (repetitions t.1:ℝ) ≤ 144/ε^2 ∧
    ∀ (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    (∀ x, |f x| ≤ 1) → Model g n P k f →
    let E := fun S => traceError Φ V (ψ S) (o S) K t.1 f g
    (∀ S tape, let y := execute n t.1 (Article.drawService (o S) K t.1) g tape
               Word n t.1 (B*(n+m+1)^u) y ∧ (cost:ℝ) + y.2 ≤ bound n B u ε) ∧
    Integrable E μ ∧ (∫ S, E S ∂μ) ≤ ε

/-- The sufficient rate may be either the sharp or the basic one.
A single choice of width and time polynomials precedes all channels,
measurement bases, sizes, accuracies and evaluation procedures. -/
def Product (d K : ℕ) (Z : ℝ) : Prop :=
  ∀ T j P k : ℕ, ∃ C q B u : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L : ℕ), 1 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ [Nonempty (Site L)] (Φ : Site L → QMap) (h : ∀ i, CPTP (Φ i)) (V : Site L → Gate Qubit),
    Sufficient Z (L*L) (minimum h V) ε →
      AtAccuracy σ d K T j P k C q B u Φ V ε

private theorem product_of_simulation (hd : 4 ≤ d)
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → EffectSampler.Simulation σ d K Z) :
    Product d K (3*Z) := by
  intro T j P k
  obtain ⟨C,q,hc⟩ := Service.polynomial d K T j hd
  obtain ⟨B,u,hb⟩ := Article.workBound_poly C q P k
  refine ⟨C*3^q,q,B,u,?_⟩
  intro σ hσ L hL ε he hu _ Φ hΦ V hr he' bits hbits r m t n cost o ho ha hs μ ψ err
  choose N _ hN using fun i => (cptp_iff (Φ i)).mp (hΦ i)
  have e : (fun i => action (N i)) = Φ := funext hN
  subst Φ
  rw [NewObservable.minimum_action] at hr
  have hmodel := fun S => (NewObservable.given_action _ _ _ _).mp (hs S)
  obtain ⟨hm,hm',_,ht⟩ := AccuracyInput.budget hbits he' (first_exists hbits he')
  change 1 ≤ ε * (m:ℝ) at hm
  change (m:ℝ) ≤ 2/ε at hm'
  have hscan : cost ≤ 40*(m+1)^2 + 128*(m+3)^2 :=
    Nat.add_le_add ht (NewObservable.triple_spec m).2
  have ht1 : t.1 = 3*m := (NewObservable.triple_spec m).1
  rw [ht1] at ha
  have hm3 : (↑(3*m:ℕ):ℝ) ≤ 6/ε := by
    push_cast
    linarith [show 6/ε = 3*(2/ε) by ring]
  have htime (S s) : (o S).time K (3*m) s ≤ C*(n+3*m+1)^q :=
    hc σ hσ L _ hL _ _ (o S) (hmodel S) s
  have ht3 : 0 < ε/3 := by positivity
  have htv := Service.mean (Article.admissible (H hσ) hL ht3 (by linarith)
    (ObservableProgram.parameter_third hm)
    (ObservableProgram.sufficient_third_grid (H hσ).rate hL he hu hr) _) ho ha hmodel
  unfold err
  rw [ht1]
  refine ⟨hm3,?_,?_,?_,ObservableCost.repetitions_ceil_le ht3
    (ObservableProgram.reciprocal_third he hm),?_,?_⟩
  · intro S s
    refine NewObservable.bound_of_budget hm' hscan ((htime S s).trans ?_)
    rw [Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · simpa only [ψ,NewObservable.law_action,BasisTrace.law_eq_hybrid] using htv.1
  · simpa only [ψ,NewObservable.law_action,BasisTrace.law_eq_hybrid] using htv.2
  · rw [repetitions,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm3 2)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by rw [div_pow]; ring)
  · intro f g hf hg E
    have hg' := Article.service_product (H hσ) hL he hu hm hr o ho _ ha hmodel hf hg htime
    obtain ⟨⟨hw,hi,herr⟩,hc'⟩ := NewObservable.evaluated hm' hscan
      (hg'.mono (hb n m) le_rfl)
    refine ⟨fun S tape => ⟨hw S tape,hc' S tape⟩,?_⟩
    simp only [E,NewObservable.traceError_action]
    exact ⟨hi,herr⟩

/-- No assumed simulator or spectral routine. Only the depth is an
input here. The provider obligations appear explicitly in AtAccuracy. -/
theorem product (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ Product d K Z := by
  obtain ⟨K,Z,hK,hZ,h⟩ := Article.sampling hd
  exact ⟨K,3*Z,hK,by positivity,product_of_simulation (by omega) (fun {_} hσ => (h hσ).2)⟩

end
end Paper.ReleaseCorollary
