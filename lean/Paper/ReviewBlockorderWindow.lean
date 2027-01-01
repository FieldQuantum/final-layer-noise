import Paper.LiteralScale
import Paper.ReviewBlockorderService
import Paper.ArticleReadout

/-!
# S5 at the logarithmic cutoff and the computable integer window

The same constants control the exact error, the printed threshold and
the finite precision program.  Only the effect replies are fixed across
the Haar average.  Gate replies are allowed to depend measurably on the
individual circuit.  The history width can be supplied at the literal
cutoff or computed from the integer accuracy request.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler
open Paper.OracleInput (bits rows rows_le WidthConstant)
open Paper.ArticleWindow (cutoff)
open Paper.CycleColumns (PolynomialIn)

variable {σ : ℕ → Fin 4} {L d w K m T j : ℕ} {a : Effects L}
  {C c ε : ℝ} {N : QubitChannel}
noncomputable section

theorem output_count (o : Service σ L d) (K m w : ℕ) (x : Site L → Bool) :
    output o K m w x =
      ((univ.filter fun s : Tape L m => (run o K m w s).1 = x).card : ℝ) /
        (2:ℝ)^OracleInput.randomBits (L*L) (512*m) := by
  unfold output LabelWords.empirical Tape
  rw [OracleInput.seed_size]
  norm_cast

def bound (N : QubitChannel) (m w : ℕ) (W : Gates σ L d) (S : Ensemble σ L d) :=
  retainedTV σ L d w (gammaEff N) (W * embed S) +
    ↑(L*L)*(140 / (2:ℝ)^bits (L*L) (512*m))

theorem bound_mean (h : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L)
    (he : 0 < ε) (hm : 1 ≤ ε*m) (hz : log (4*C/ε)/c ≤ ↑(L*L)*gammaEff N)
    (hw : cutoff L C c ε ≤ w) (hs : w ≤ L/4 ∨ w = L) (W : Gates σ L d) :
    Integrable (bound N m w W) (productHaar (Index σ L d)) ∧
    (∫ S, bound N m w W S ∂productHaar (Index σ L d)) ≤ ε := by
  have hg := (Heterogeneous.channel_bounds N).1
  have hi := ArticleWindow.interpolation h hL he hg.1 hg.2 hz hw hs
  have hb := finite_budget (L*L) he hm
  obtain ⟨hf,ht⟩ := shifted_transfer σ L d w (gammaEff N) W
  refine ⟨hf.add (integrable_const _), ?_⟩
  unfold bound
  rw [integral_add hf (integrable_const _), ht, integral_const]
  simp [-Nat.cast_mul]
  linarith only [hi,hb]

def Guarantee (σ : ℕ → Fin 4) (L d K m w : ℕ) (N : QubitChannel) (ε : ℝ) : Prop :=
  ∀ (T j : ℕ) (o : Ensemble σ L d → Service σ L d) (a : Effects L),
    Service.Regular o → (∀ S, (o S).effects m = a) →
    (∀ S, (o S).Model (embed S) (fun _ => N) T j) →
    let F := fun S => tv (noisyBorn N (state σ L d (embed S))) (output (o S) K m w)
    let μ := productHaar (Index σ L d)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
    ∀ S s, (run (o S) K m w s).2 ≤ budget d K (allowance d T j (L*L) m) (L*L) m

theorem admissible (hσ : Cyclic σ) (hd : 4 ≤ d) (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hz : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*gammaEff N) (hw : cutoff L C c ε ≤ w)
    (hs : w ≤ L/4 ∨ w = L) (hu : w ≤ rows L K (512*m)) :
    Guarantee σ L d K m w N ε := by
  intro T j o a ho ha hv F μ
  have hq := output_measurable ho ha hv K w
  suffices hmean : Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε from
    ⟨hmean.1,hmean.2,fun S s => run_cost hσ hL hd (hv S) hu s⟩
  by_cases hl : L = 1
  · subst L
    refine actual_mean (M := fun _ => N) (G := fun _ => ε) (integrable_const _)
      (by simp) hq (fun S => ?_)
    rw [output_eq (hv S),fromWords,if_pos rfl]
    refine (singleton_tv ((hv S).supplied m) K).trans ?_
    have hb := finite_budget 1 he hm
    simp only [Nat.cast_one,one_mul] at hb
    linarith
  have hL' : 2 ≤ L := by omega
  letI : Nonempty (Site L) := ⟨⟨0,hL⟩,⟨0,hL⟩⟩
  let A := allowance d T j (L*L) m
  obtain ⟨hi,ht⟩ := bound_mean h hL he hm (hz.resolve_left hl) hw hs
    (shift hσ hL' hd (measurements A m a))
  refine actual_mean (M := fun _ => N) hi ht hq (fun S => ?_)
  have hp := words_tv hσ hL' hd ((hv S).supplied m) K (hu.trans (rows_le _ _ _))
  rw [Article.homogeneous,ha S] at hp
  rw [output_eq (hv S),ha S]
  exact hp

/-- Uniform S5 statement.  The short-window bound and finite-precision
guarantees hold with the very same constants.  The single-site branch
uses the direct probability and needs no lower bound on the rate. -/
theorem explicit (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      (∀ T j, PolynomialIn (fun n m => budget d K (allowance d T j n m) n m)) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ {L : ℕ}, 1 ≤ L → ∀ N : QubitChannel,
      (∀ w : ℕ, 1 ≤ w → w ≤ L/4 →
        (∫ S, tv (noisyBorn N (state σ L d (embed S))) (ideal N w S)
          ∂productHaar (Index σ L d)) ≤
          C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*gammaEff N)))) ∧
      ∀ {m : ℕ} {ε : ℝ}, 0 < ε → 1 ≤ ε*m →
      (L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*gammaEff N) →
      cutoff L C c ε ≤ rows L K (512*m) ∧
      Guarantee σ L d K m (cutoff L C c ε) N ε ∧
      Guarantee σ L d K m (rows L K (512*m)) N ε := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant hc C
  refine ⟨C,c,K,hC,hc,hk,fun T j => budget_polynomial d K (allowance_polynomial d T j),?_⟩
  intro σ hσ L hL N
  have hd' : 4 ≤ d := by omega
  refine ⟨?_,?_⟩
  · intro w hw hs
    have hg := (Heterogeneous.channel_bounds N).1
    exact (ideal_mean hσ (by omega : 2 ≤ L) hd' N w).2.trans
      ((H hσ).short L w _ hL hs hg.1 hg.2)
  intro m ε he hm hz
  have hm' : 1 ≤ ε * (↑(512*m:ℕ) : ℝ) := by push_cast; linarith
  have hw := ArticleWindow.cutoff_le (H hσ) hK hL he hm'
  refine ⟨hw,admissible hσ hd' (H hσ) hL he hm hz le_rfl ?_ hw,
    admissible hσ hd' (H hσ) hL he hm hz hw ?_ le_rfl⟩
  · unfold ArticleWindow.cutoff AdaptiveWindow.window
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  · unfold rows
    dsimp only
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl

end
end Paper.ReviewBlockorder
