import Paper.NewObservable
import Paper.ReviewBlockorderTensor

/-!
# Product-basis data expressed using the channel maps

The pullback, its spectral gap, the tensor-product measurement law and
the expectation in S7 can all be specified before selecting any Kraus
matrices. Only four real components of the local binary effect are used
by the sampler.
-/
set_option autoImplicit false
namespace Paper.NewObservable
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.BasisTrace (rotated rotateChannel pureDensity rotation observable)
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.EffectSampler (Service common)
noncomputable section

/-- Matrix-unit responses for the zero effect after the basis change.
The indices are transposed because the pairing is the trace of a product. -/
def pullback (Φ : QMap) (V : Gate Qubit) : Mat Qubit :=
  Matrix.of fun i j => (V.val * Φ (elementary j i) * star V.val) 0 0

theorem pullback_action (N : QubitChannel) (V : Gate Qubit) :
    pullback (action N) V = effect0 (rotateChannel N V) := by
  rw [← action_effect]
  ext i j
  change (V.val * applyChannel N (elementary j i) * star V.val) 0 0 =
    applyChannel (rotateChannel N V) (elementary j i) 0 0
  rw [BasisTrace.apply_rotateChannel]

theorem pullback_trace (Φ : QMap) (V : Gate Qubit) (ρ : Mat Qubit) :
    (pullback Φ V * ρ).trace = (V.val * Φ ρ * star V.val) 0 0 := by
  rw [Matrix.trace_mul_comm]
  conv_rhs => rw [elementary_expand ρ]
  simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,pullback,Matrix.of_apply]

theorem hermitian {Φ : QMap} (h : CPTP Φ) (V : Gate Qubit) :
    (pullback Φ V).IsHermitian := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff Φ).mp h
  rw [pullback_action]
  exact effect0_isHermitian _

def localRate {Φ : QMap} (h : CPTP Φ) (V : Gate Qubit) : ℝ :=
  let eig := (hermitian h V).eigenvalues
  1 - (max (eig 0) (eig 1) - min (eig 0) (eig 1))

theorem localRate_action (N : QubitChannel) (V : Gate Qubit) (h : CPTP (action N)) :
    localRate h V = gammaEff (rotateChannel N V) := by
  have eq {A B : Mat Qubit} (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A = B) :
      ha.eigenvalues = hb.eigenvalues := by subst B; rfl
  unfold localRate
  rw [eq (hermitian h V) (effect0_isHermitian _) (pullback_action N V)]
  rfl

variable {σ : ℕ → Fin 4} {d L T j : ℕ} {Φ : Site L → QMap}

def minimum [Nonempty (Site L)] (h : ∀ i, CPTP (Φ i)) (V : Site L → Gate Qubit) : ℝ :=
  univ.inf' univ_nonempty (fun i => localRate (h i) (V i))

theorem minimum_action [Nonempty (Site L)] (N : Site L → QubitChannel)
    (h : ∀ i, CPTP (action (N i))) (V : Site L → Gate Qubit) :
    minimum h V = common (rotated N V) := by
  unfold minimum common
  simp only [localRate_action,BasisTrace.rotated]

def productLaw (Φ : Site L → QMap) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) (x : Site L → Bool) : ℝ :=
  let a := configBoolEquiv (Site L) x
  ((rotation V * tensorAction Φ (pureDensity ψ) * star (rotation V)) a a).re

def traceTarget (Φ : Site L → QMap) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) (f : (Site L → Bool) → ℝ) : ℂ :=
  (observable V f * tensorAction Φ (pureDensity ψ)).trace

theorem law_action (N : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) :
    productLaw (fun i => action (N i)) V ψ = BasisTrace.law N V ψ := by
  funext x
  simp only [productLaw,tensor_action_eq,BasisTrace.law]

theorem trace_action (N : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) (f : (Site L → Bool) → ℝ) :
    traceTarget (fun i => action (N i)) V ψ f = ObservableProgram.target N V ψ f := by
  rw [traceTarget,tensor_action_eq]
  rfl

theorem trace_mean (h : ∀ i, CPTP (Φ i)) (V : Site L → Gate Qubit)
    (ψ : State (Site L)) (f : (Site L → Bool) → ℝ) :
    traceTarget Φ V ψ f = (ObservableMean.mean (productLaw Φ V ψ) f : ℂ) := by
  choose N _ ha using fun i => (cptp_iff (Φ i)).mp (h i)
  rw [← funext ha,trace_action,law_action]
  exact BasisTrace.trace_eq_law_mean _ _ _ _

/-- A precision and cost contract directly on local effect data and gate
entries. No query asks the provider for eigenvectors or Kraus matrices. -/
structure Given (o : Service σ L d) (U : Gates σ L d)
    (Φ : Site L → QMap) (V : Site L → Gate Qubit) (T j : ℕ) : Prop where
  re : ∀ k a b p, (o.entry k a b false p).Certified p
    (T*(L*L+p+1)^j) ((U k).val a b).re
  im : ∀ k a b p, (o.entry k a b true p).Certified p
    (T*(L*L+p+1)^j) ((U k).val a b).im
  components : ∀ i p,
    let E := pullback (Φ i) (V i)
    let A := T*(L*L+p+1)^j
    let r := o.readout i p
    r.tl.Certified p A (E 0 0).re ∧ r.br.Certified p A (E 1 1).re ∧
      r.re.Certified p A (E 0 1).re ∧ r.im.Certified p A (E 0 1).im

theorem given_action (o : Service σ L d) (U : Gates σ L d)
    (N : Site L → QubitChannel) (V : Site L → Gate Qubit) :
    Given o U (fun i => action (N i)) V T j ↔ o.Model U (rotated N V) T j := by
  constructor
  · intro h
    refine ⟨h.re,h.im,fun i p => ?_⟩
    have h' := h.components i p
    simp only [pullback_action] at h'
    exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2⟩
  · intro h
    refine ⟨h.re,h.im,fun i p => ?_⟩
    simp only [pullback_action]
    have h' := h.effect i p
    exact ⟨h'.tl,h'.br,h'.re,h'.im⟩

/-- Consistency of the input relation via measurable choices of words.
This existence statement imposes no computability on arbitrary real data. -/
theorem admissible_replies (σ : ℕ → Fin 4) (d : ℕ)
    (h : ∀ i, CPTP (Φ i)) (V : Site L → Gate Qubit) :
    ∃ o : Ensemble σ L d → Service σ L d, Service.Regular o ∧
      (∀ S m, (o S).effects m = (o 1).effects m) ∧
      ∀ S, Given (o S) (embed S) Φ V 16 1 := by
  choose N _ ha using fun i => (cptp_iff (Φ i)).mp (h i)
  obtain ⟨o,a,ho,he,hg⟩ := Service.exists_regular σ d (rotated N V)
  refine ⟨o,ho,fun S m => (he S m).trans (he 1 m).symm,fun S => ?_⟩
  rw [← funext ha,given_action]
  exact hg S

end
end Paper.NewObservable
