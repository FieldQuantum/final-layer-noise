import Paper.RouteEstimatesXEB

/-!
# SM S9. Sycamore estimator at the displayed depths

There are four conditional paths for each patch of each instance.
Conditioning always refers to the complete 40-cycle circuit. The target
uses the independent fault law only up to the requested prefix. The
window width is five. The displayed XEB is computed against the ideal
patch law before readout. This treatment includes any normalized patch
Born laws supplied by a simulator.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Sycamore

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional Paper.Empirical.Calibration
open Paper.Circuit (Site)
open FinalLayer (push)
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {layer : I → Fin 81} {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}

abbrev Laws (A : I → Type) (layer : I → Fin 81) (V : Type) :=
  ∀ d : Fin 41, (∀ i : ↥(through layer d), A i) → (V → Bool) → ℝ

def output (P : Laws A layer V) (e : V ↪ Site L) (d : Fin 41)
    (u : ∀ i : ↥(through layer d), A i) :=
  fairProposal 0.026 (P d u) e 5

def realized (P : Laws A layer V) (e : V ↪ Site L) :=
  atDepth (through layer) (output P e)

def ideal (P : Laws A layer V) (z : ∀ i, A i) (d : Fin 41) :=
  P d (portion (through layer d) z)

variable {w : ∀ i, A i → ℝ} {z : ∀ i, A i} {P : Laws A layer V} {m : Fin 41 → ℕ}

def target (w : ∀ i, A i → ℝ) (z : ∀ i, A i) (P : Laws A layer V)
    (e : V ↪ Site L) (d : Fin 41) : ℝ :=
  score (Fintype.card V) (ideal P z d)
    (push (product (portion (through layer d) w)) (output P e d))

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [DecidableEq I] in
theorem output_sum (hp : ∀ d u y, 0 ≤ P d u y) (sp : ∀ d u, ∑ y, P d u y = 1)
    (e : V ↪ Site L) (d : Fin 41) (u : ∀ i : ↥(through layer d), A i) :
    ∑ y, output P e d u y = 1 := fair_sum (hp d u) (sp d u) _ _ _

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [DecidableEq I] in
theorem output_nonneg (hp : ∀ d u y, 0 ≤ P d u y)
    (e : V ↪ Site L) (d : Fin 41) (u : ∀ i : ↥(through layer d), A i) (y : V → Bool) :
    0 ≤ output P e d u y := fair_nonneg (hp d u) (by norm_num) e 5 y

theorem normalized (hw : ∀ i x, 0 ≤ w i x) (sw : ∀ i, ∑ x, w i x = 1)
    (hz : product w z < 1) (hp : ∀ d u y, 0 ≤ P d u y) (sp : ∀ d u, ∑ y, P d u y = 1)
    (e : V ↪ Site L) (m : Fin 41 → ℕ) :
    let p := product w
    let K := realized P e
    (∀ r, 0 ≤ paths p z m K r) ∧ (∑ r, paths p z m K r) = 1 ∧
    (∀ r, 0 ≤ replayLaw p z m K r) ∧ (∑ r, replayLaw p z m K r) = 1 := by
  have sk (x : ∀ i, A i) (d) : ∑ y, realized P e x d y = 1 := output_sum hp sp e _ _
  have hk (x : ∀ i, A i) (d) (y) : 0 ≤ realized P e x d y := output_nonneg hp e _ _ y
  exact ⟨paths_nonneg (nonneg_product hw) hz hk, paths_sum (sum_product sw) hz sk m,
    replay_nonneg (nonneg_product hw) hz hk,replay_sum (sum_product sw) hz sk m⟩

/-- Unbiasedness of both designs at every prefix. The first uses
explicit branch weights. The second chooses a path for each shot. -/
theorem expectation (hw : ∀ i x, 0 ≤ w i x) (sw : ∀ i, ∑ x, w i x = 1)
    (hz : product w z < 1) (hp : ∀ d u y, 0 ≤ P d u y) (sp : ∀ d u, ∑ y, P d u y = 1)
    (e : V ↪ Site L) (d : Fin 41) (hm : 0 < m d) :
    mean (paths (product w) z m (realized P e))
        (fourXEB (product w) z m d (ideal P z d)) = target w z P e d ∧
    mean (replayLaw (product w) z m (realized P e))
      (fun r => xeb (Fintype.card V) (ideal P z d) (r.2 d)) = target w z P e d := by
  have h := four_prefix hw sw hz (output_sum hp sp e) d hm (linear (ideal P z d))
  have hpre : ∑ u, product (portion (through layer d) w) u = 1 :=
    patch_normalized _ (fun i => sw i)
  have he : mean (product (portion (through layer d) w))
      (fun u => mean (output P e d u) (linear (ideal P z d))) = target w z P e d := by
    rw [target,score_mix hpre]
    simp_rw [fun u => linear_mean (ideal P z d) (output_sum hp sp e d u)]
  rw [fourXEB_eq _ _ _ hm,replayXEB_eq _ hm]
  exact ⟨h.1.trans he,h.2.trans he⟩

/-- Conditional mean score associated to a single full trajectory. -/
def prefixScore (P : Laws A layer V) (z : ∀ i, A i) (e : V ↪ Site L) (d : Fin 41)
    (x : ∀ i, A i) :=
  score (Fintype.card V) (ideal P z d) (output P e d (portion (through layer d) x))

theorem cross_depth (sw : ∀ i, ∑ x, w i x = 1) (hz : product w z < 1)
    (hp : ∀ d u y, 0 ≤ P d u y) (sp : ∀ d u, ∑ y, P d u y = 1)
    (e : V ↪ Site L) {d d' : Fin 41} (hne : d ≠ d') (hd : 0 < m d) (hd' : 0 < m d') :
    let c := (1-product w z)^2 / 4 * covariance (except (product w) z)
      (prefixScore P z e d) (prefixScore P z e d')
    covariance (paths (product w) z m (realized P e))
      (fourXEB (product w) z m d (ideal P z d)) (fourXEB (product w) z m d' (ideal P z d')) = c ∧
    covariance (replayLaw (product w) z m (realized P e))
      (fun r => xeb (Fintype.card V) (ideal P z d) (r.2 d))
      (fun r => xeb (Fintype.card V) (ideal P z d') (r.2 d')) = c := by
  have h := prefix_covariance sw hz (output_sum hp sp e) hne hd hd'
    (linear (ideal P z d)) (linear (ideal P z d'))
  dsimp only at h
  simp_rw [fun u => linear_mean (ideal P z d) (output_sum hp sp e d u),
    fun u => linear_mean (ideal P z d') (output_sum hp sp e d' u)] at h
  intro c
  rw [fourXEB_eq _ _ _ hd,fourXEB_eq _ _ _ hd',replayXEB_eq _ hd,replayXEB_eq _ hd']
  exact h

end
end Paper.RouteEstimates.Sycamore
