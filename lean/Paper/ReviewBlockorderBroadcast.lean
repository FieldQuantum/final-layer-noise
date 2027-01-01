import Paper.ReviewBlockorderLabels

/-!
# One physical measurement, one rounded code

We use any one designated site's readout oracle for all the identical
channels.  Every invocation is charged, including repeated calls.  The
sampling loop then has only the three decisions of S5.  A separate
estimate compares the exact measured state with the law in the rounded
basis, preserving the true eigenvalues throughout that estimate.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (Code)
open Paper.OracleInput (bits gateBits)
open Paper.CycleCircuit Paper.EffectSampler
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (embed productHaar)
open Paper.BasisTrace (noisyState pureDensity)

variable {σ : ℕ → Fin 4} {L d T j K b w m : ℕ} {H : Code} {N : QubitChannel}
  {U : Gates σ L d} {ε : ℝ}

def broadcast (i : Site L) (o : Service σ L d) : Service σ L d :=
  ⟨o.entry,fun _ => o.readout i⟩

theorem broadcast_model (i : Site L) {o : Service σ L d}
    (h : o.Model U (fun _ => N) T j) :
    (broadcast i o).Model U (fun _ => N) T j :=
  ⟨h.re,h.im,fun _ => h.effect i⟩

theorem broadcast_run (i : Site L) {o : Service σ L d}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hw : w ≤ L)
    (ho : o.Model U (fun _ => N) T j) (K : ℕ) (s : Tape L m) :
    let b := bits (L*L) (512*m)
    let r := gateBits L d (512*m)
    let H := o.codes b (b+1) i
    let z := o.gates (r+10) (r+10+2)
    H.Valid N b ∧
      (run (broadcast i o) K m w s).1 =
        LabelWords.simulate
          (CyclePrecision.build (CycleEffectTable.prepare r (edges_touching_nonempty hσ hL hd)
            (fun _ => H.rotation (r+10)) z)) w (fun _ => threeCount b H) s := by
  intro b r H z
  letI : Nonempty (Site L) := ⟨i⟩
  have hc : H.Valid N b := by
    unfold H b
    rw [ho.codes_eq]
    exact (ho.supplied m).valid i
  have hg : CyclePrecision.Answers U (r+10) z := by
    unfold z r
    rw [ho.gates_eq]
    exact (ho.supplied m).answers
  refine ⟨hc,?_⟩
  simp only [run,Service.control_eq,Service.params,decide_eq_true_eq,
    if_neg (show L ≠ 1 by omega)]
  exact sample_three hσ hL hd hc hg hw s

theorem broadcast_guarantee (g : Guarantee σ L d K m w N ε)
    (i : Site L) {o : Ensemble σ L d → Service σ L d} (ho : Service.Regular o)
    {a : EffectPrecision.RawEffect} (ha : ∀ S, (o S).effects m i = a)
    (hv : ∀ S, (o S).Model (embed S) (fun _ => N) T j) :
    let F := fun S => tv (noisyBorn N (state σ L d (embed S)))
      (output (broadcast i (o S)) K m w)
    let μ := productHaar (Index σ L d)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
    ∀ S s, (run (broadcast i (o S)) K m w s).2 ≤
      budget d K (allowance d T j (L*L) m) (L*L) m :=
  g T j (fun S => broadcast i (o S)) (fun _ => a) ⟨ho.entries⟩
    (fun S => funext (fun _ => ha S)) (fun S => broadcast_model i (hv S))

theorem basis_tv {I : Type} [Fintype I] [DecidableEq I]
    (h : H.Valid N b) (ψ : State I) (hψ : normSqState ψ = 1) :
    tv (fun x => (noisyState (fun _ => N) (pureDensity ψ)
        (configBoolEquiv I x) (configBoolEquiv I x)).re)
      (push (bornProb (applyAllSingles (fun _ => H.basis) ψ))
        (Heterogeneous.productKernel (fun _ => gammaEff N) (fun _ => fillBias N))) ≤
      (Fintype.card I : ℝ) * (16 / (2:ℝ)^b) := by
  simp only [physical]
  exact EffectHybrid.tv_le (fun _ => N) (fun _ => H.basis) (fun _ => h.basis) ψ hψ

theorem basis_budget (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h : H.Valid N (bits (L*L) (512*m))) (ψ : State (Site L)) (hψ : normSqState ψ = 1) :
    tv (fun x => (noisyState (fun _ => N) (pureDensity ψ)
        (configBoolEquiv (Site L) x) (configBoolEquiv (Site L) x)).re)
      (push (bornProb (applyAllSingles (fun _ => H.basis) ψ))
        (Heterogeneous.productKernel (fun _ => gammaEff N) (fun _ => fillBias N))) ≤ ε/16 := by
  refine (basis_tv h ψ hψ).trans ?_
  rw [show Fintype.card (Site L) = L*L by simp [Site]]
  have hh := OracleInput.coin_budget (L*L) (by positivity : 0 < ε/512)
    (EffectSampler.enlarge hm)
  rw [div_eq_mul_inv (8:ℝ)] at hh
  rw [div_eq_mul_inv (16:ℝ)]
  linarith

end Paper.ReviewBlockorder
