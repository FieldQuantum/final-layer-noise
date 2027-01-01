import Paper.ReviewDeletionProposition
import Paper.EffectServiceWitness
import Paper.ObservableProgramService
import Paper.BlochRateExamples

/-!
# Simultaneous witnesses for the physical S7 service hypotheses

On even grids use two strengths of amplitude damping. Their effective
rates stay distinct in every choice of product bases. Both rates vanish
as the reciprocal of the number of sites at fixed accuracy. The same
measurable rounded replies give a sampling bound and the pair-parity
trace bound with the exact Boolean evaluator. As in the service model,
charges for replies do not establish efficient digit generation for
arbitrary real inputs.
-/

set_option autoImplicit false

namespace Paper.OperationalWitness
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.CycleCircuit
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (Service common)
open Paper.BasisTrace (rotated)
open Paper.ObservableProgram (signEvaluation sign_model)
open Paper.ArticleEvaluator (Guarantee)
open Filter Topology
noncomputable section

variable {σ : ℕ → Fin 4} {L d l : ℕ}

/-- One site uses strength `g`, all the others use `3*g`. The choice is
independent of the circuit, the product basis and the desired observable. -/
theorem two_strengths {g : ℝ} (hg : 0 < g) (hg' : 3*g < 1)
    (x y : Site L) (hne : x ≠ y) :
    ∃ N : Site L → QubitChannel,
      (∀ i, ∃ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1),
        a = (if i = x then g else 3*g) ∧ N i = amplitudeDampingChannel a h0 h1) ∧
      ∀ V : Site L → Gate Qubit,
        (∀ i, g/2 ≤ gammaEff (rotated N V i) ∧ gammaEff (rotated N V i) ≤ 3*g) ∧
        gammaEff (rotated N V x) < gammaEff (rotated N V y) := by
  let a := fun i : Site L => if i = x then g else 3*g
  have ha (i : Site L) : g ≤ a i ∧ a i ≤ 3*g := by
    unfold a
    split <;> constructor <;> linarith
  have h0 (i) := hg.le.trans (ha i).1
  have h1 (i) := (ha i).2.trans hg'.le
  let N := fun i => amplitudeDampingChannel (a i) (h0 i) (h1 i)
  refine ⟨N,fun i => ⟨a i,h0 i,h1 i,rfl,rfl⟩,?_⟩
  intro V
  have rates (i) : a i / 2 ≤ gammaEff (rotated N V i) ∧ gammaEff (rotated N V i) ≤ a i := by
    obtain ⟨hl,hm,hu⟩ := BlochRate.damping_all_bases (h0 i) (h1 i) (V i)
    exact ⟨hl.trans hm,hu⟩
  constructor
  · intro i
    exact ⟨(div_le_div_of_nonneg_right (ha i).1 (by norm_num)).trans (rates i).1,
      (rates i).2.trans (ha i).2⟩
  · refine lt_of_le_of_lt (rates x).2 (lt_of_lt_of_le ?_ (rates y).1)
    simp only [a,if_pos rfl,if_neg hne.symm]
    linarith

/-- The actual service, sampler and evaluator. In particular the replies
for the single-site effects are static over all gate samples. -/
def PairExperiment (σ : ℕ → Fin 4) (d K C q B b : ℕ)
    (N : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (e : Fin l ⊕ Fin l ≃ Site L) (ε : ℝ) : Prop :=
  let o := fun S : CyclePrecision.Ensemble σ L d => Service.selection (embed S) (rotated N V)
  let m := ⌈1/ε⌉₊
  let μ := productHaar (Index σ L d)
  let ψ := fun S => state σ L d (embed S)
  let err := fun S => tv (BasisTrace.law N V (ψ S)) ((o S).distribution K m)
  Service.Regular o ∧ (∀ S, (o S).Model (embed S) (rotated N V) 16 1) ∧
  (∀ S p, (o S).effects p = Service.selectedEffects (rotated N V) p) ∧
  (∀ S s, (o S).time K m s ≤ C*(L*L+m+1)^q) ∧
  Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε ∧
  Guarantee μ N V ψ (fun S => Article.drawService (o S) K m)
    (WalshProduct.physicalValue e) (signEvaluation e) (L*L) m (B*(L*L+m+1)^b) (3*ε)

/-- No service, model, pairing or effective-rate assumption is needed.
Even for arbitrary fixed local bases the two damping strengths give two
distinct interior effective rates. The polynomial coefficients precede
the accuracy, grid size, basis and cyclic order. -/
theorem damping_pair (hd : 550 ≤ d) :
    ∃ (K C q B b : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let a := 2 * (Z * log (2/ε))
      0 < a ∧ Tendsto (fun n : ℕ => 3*a/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ t : ℕ in atTop,
        let L := 2*t
        let n := L*L
        let g := a/(n:ℝ)
        0 < g ∧ 3*g < 1 ∧
        ∃ (e : Fin (t*L) ⊕ Fin (t*L) ≃ Site L) (x y : Site L) (N : Site L → QubitChannel),
          x ≠ y ∧
          (∀ i, ∃ (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1),
            u = (if i = x then g else 3*g) ∧ N i = amplitudeDampingChannel u h0 h1) ∧
          ∀ V : Site L → Gate Qubit,
            (∀ i, g/2 ≤ gammaEff (rotated N V i) ∧ gammaEff (rotated N V i) ≤ 3*g) ∧
            gammaEff (rotated N V x) < gammaEff (rotated N V y) ∧
            ∀ {σ : ℕ → Fin 4}, Cyclic σ → PairExperiment σ d K C q B b N V e ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.observable_proposition hd
  obtain ⟨C,q,B,b,h⟩ := H 16 1 2 1
  refine ⟨K,C,q,B,b,Z,hK,hZ,?_⟩
  intro ε he he' a
  have ha : 0 < a := mul_pos (by norm_num)
    (mul_pos hZ (log_pos ((lt_div_iff₀ he).mpr (by linarith))))
  refine ⟨ha,tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
  have hevent : ∀ᶠ t : ℕ in atTop, 3*a < (t:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hevent,eventually_ge_atTop 1] with t ht ht'
  intro L n g
  have hL : 2 ≤ L := by unfold L; omega
  have htL : t ≤ L := by unfold L; omega
  have htn : t ≤ n := htL.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hn : 3*a < (n:ℝ) := ht.trans_le (by exact_mod_cast htn)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hg : 0 < g := div_pos ha hn'
  have hg' : 3*g < 1 := by
    rw [show 3*g = 3*a/(n:ℝ) by simp [g,mul_div_assoc]]
    exact (div_lt_one hn').mpr hn
  have hcard : L*L = 2*(t*L) := by unfold L; ring
  let e : Fin (t*L) ⊕ Fin (t*L) ≃ Site L :=
    Fintype.equivOfCardEq (by simpa [Site,two_mul] using hcard.symm)
  let i : Fin (t*L) := ⟨0,by positivity⟩
  let x := e (Sum.inl i)
  let y := e (Sum.inr i)
  have hne : x ≠ y := fun heq => Sum.inl_ne_inr (e.injective heq)
  haveI : Nonempty (Site L) := ⟨x⟩
  obtain ⟨N,hN,hV⟩ := two_strengths hg hg' x y hne
  refine ⟨hg,hg',e,x,y,N,hne,hN,?_⟩
  intro V
  obtain ⟨hv,hdist⟩ := hV V
  refine ⟨hv,hdist,?_⟩
  intro σ hσ
  have hmin : g/2 ≤ common (rotated N V) := le_inf' _ _ fun j _ => (hv j).1
  have hr : Z * log (2/ε) ≤ (n:ℝ) * common (rotated N V) := by
    have heq : (n:ℝ) * g = a := mul_div_cancel₀ a hn'.ne'
    dsimp only [a] at heq
    linarith only [heq,mul_le_mul_of_nonneg_left hmin hn'.le]
  let o := fun S : CyclePrecision.Ensemble σ L d => Service.selection (embed S) (rotated N V)
  have ho : Service.Regular o := Service.selection_regular _
  have hs (S) : (o S).Model (embed S) (rotated N V) 16 1 := Service.selection_model _ _
  obtain ⟨htime,hi,htv,hest⟩ := h hσ L (by omega) ε he he' N V hr
    (Service.selectedEffects (rotated N V) ⌈1/ε⌉₊) o (WalshProduct.physicalValue e)
    (signEvaluation e) ho (fun _ => rfl) hs
  exact ⟨ho,hs,fun _ _ => rfl,htime,hi,htv,
    hest (WalshProduct.physical_value_bound e) (sign_model e hcard)⟩

end
end Paper.OperationalWitness
