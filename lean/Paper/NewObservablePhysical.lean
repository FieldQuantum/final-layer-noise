import Paper.NewObservableMaps

/-!
# Global observables for heterogeneous linear CPTP maps

All numerics of the program come from certified gate, pullback and
function replies. A Kraus representation is selected only in the proof.
The displayed error is the conditional expectation over the finite seed
arrays of the difference between the decoded fraction and the physical
trace. The outer average is over the random circuit.
-/

set_option autoImplicit false
namespace Paper.NewObservable
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.EffectSampler (Service Tape)
open Paper.ArticleEvaluator (Evaluation Model execute Word)
open Paper.ObservableCost (repetitions)
open Paper.AccuracyInput (Represents first_exists)
noncomputable section
variable {L d K : ℕ} {Z : ℝ} {σ : ℕ → Fin 4}

def traceError (Φ : Site L → QMap) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) (o : Service σ L d) (K m : ℕ)
    (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)) : ℝ :=
  (∑ r : Fin (repetitions m) → Tape L m,
    let y := (execute (L*L) m (Article.drawService o K m) g r).1
    ‖(((y.1 : ℚ) / y.2 : ℚ) : ℂ) - traceTarget Φ V ψ f‖) /
    Fintype.card (Fin (repetitions m) → Tape L m)

theorem traceError_action (N : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) (o : Service σ L d) (K m : ℕ)
    (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)) :
    traceError (fun i => action (N i)) V ψ o K m f g =
      ArticleEvaluator.error N V ψ (Article.drawService o K m) f g (L*L) m := by
  simp only [traceError,trace_action,ArticleEvaluator.error]

/-- S7 with no Kraus parameters in the input, measurement or output.
The leading-bit scan contributes to both per-tape bounds. -/
def Physical (d K : ℕ) (Z : ℝ) : Prop :=
  ∀ T j P k : ℕ, ∃ C q B u : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ), 1 ≤ L → ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
    ∀ [Nonempty (Site L)] (Φ : Site L → QMap) (h : ∀ i, CPTP (Φ i)) (V : Site L → Gate Qubit),
    Z * log (2/ε) / ↑(L*L) ≤ minimum h V →
    ∀ (o : Ensemble σ L d → Service σ L d) (bits : ℕ → Bool) (hb : Represents bits ε),
    let r := AccuracyInput.read bits (first_exists hb he)
    let m := r.1
    let n := L*L
    Service.Regular o → (∀ S, (o S).effects m = (o 1).effects m) →
    (∀ S, Given (o S) (embed S) Φ V T j) →
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    let err := fun S => tv (productLaw Φ V (ψ S)) ((o S).distribution K m)
    (m:ℝ) ≤ 2/ε ∧
    (∀ S s, (r.2:ℝ) + (o S).time K m s ≤ bound n C q ε) ∧
    Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε ∧
    ⌈4/ε^2⌉₊ ≤ repetitions m ∧
    ∀ (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    (∀ x, |f x| ≤ 1) → Model g n P k f →
    let E := fun S => traceError Φ V (ψ S) (o S) K m f g
    (∀ S tape, let y := execute n m (Article.drawService (o S) K m) g tape
               Word n m (B*(n+m+1)^u) y ∧ (r.2:ℝ) + y.2 ≤ bound n B u ε) ∧
    Integrable E μ ∧ (∫ S, E S ∂μ) ≤ 3*ε

theorem physical_of_sampling (H : Sampling d K Z) : Physical d K Z := by
  intro T j P k
  obtain ⟨C,q,B,u,h⟩ := H T j P k
  refine ⟨C,q,B,u,?_⟩
  intro σ hσ L hL ε he he' _ Φ hΦ V hr o bits hb r m n ho ha hs μ ψ err
  choose N _ hN using fun i => (cptp_iff (Φ i)).mp (hΦ i)
  have e : (fun i => action (N i)) = Φ := funext hN
  subst Φ
  rw [minimum_action] at hr
  have hmodel := fun S => (given_action _ _ _ _).mp (hs S)
  obtain ⟨hm,ht,hi,hmean,hreps,hf⟩ := h hσ L hL ε he he' N V hr o bits hb ho ha hmodel
  refine ⟨hm,ht,?_,?_,hreps,?_⟩
  · simpa only [err,ψ,law_action] using hi
  · simpa only [err,ψ,law_action] using hmean
  intro f g hval hg E
  obtain ⟨⟨hw,hint,hmae⟩,hc⟩ := hf f g hval hg
  refine ⟨fun S tape => ⟨hw S tape,hc S tape⟩,?_⟩
  simp only [E,traceError_action]
  exact ⟨hint,hmae⟩

/-- Both main-text guarantees and the arXiv product-basis proposition
hold with one width schedule and every sufficiently large common
coefficient in the two main-text rate hypotheses. -/
theorem physical (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ Physical d K Z ∧
      ∀ R ≥ 3*Z, Article.BinaryGuarantee d K R ∧ Estimating d K R := by
  obtain ⟨K,Z,hK,hZ,hp,ht⟩ := joint hd
  exact ⟨K,Z,hK,hZ,physical_of_sampling hp,ht⟩

end
end Paper.NewObservable
