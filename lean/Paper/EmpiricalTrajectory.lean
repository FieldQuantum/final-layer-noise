import Paper.EmpiricalReset
import Paper.EmpiricalSuffix

/-!
# Figure 4. From replacement trajectories to the measured TV bound

The hidden sixteen-Pauli draws are averaged within a trajectory. Each
trajectory uses one binary table and one suffix elimination sweep. The
remaining randomness (gates, replacement flags and readout masks) is
averaged outside the sweep. This distinction is essential for conditional
probabilities of mixtures.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.ObservableMean Paper.Circuit Paper.Sampler Paper.Empirical.Suffix
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def table (gs : List (Pulse V)) : Fin (columns gs).length → V → F :=
  fun i => xBits ((columns gs).get i)

theorem run_spectrum (gs : List (Pulse V)) : DiscreteSpectrum (run gs).law := by
  intro A ha
  rw [← Ensemble.coeff_Z] at ha ⊢
  exact ((run_represents gs).discrete _).resolve_left (pow_ne_zero _ ha)

theorem run_walsh (gs : List (Pulse V)) (A : Finset V) :
    walsh (run gs).law A ≠ 0 ↔ ∀ i, directionSign (table gs i) A = 1 := by
  have h := (run_represents gs).test (Paper.CircuitDisintegration.wordZ A)
  rw [Ensemble.coeff_Z] at h
  simp_rw [wordPhase_Z] at h
  constructor
  · intro ha i
    exact h.mp (run_spectrum gs A ha) _ (List.get_mem _ i)
  · intro ha he
    have hh : walsh (run gs).law A ^ 2 = 1 := by
      apply h.mpr
      intro q hq
      obtain ⟨i,rfl⟩ := List.get_of_mem hq
      exact ha i
    rw [he] at hh
    norm_num at hh

theorem run_directions (gs : List (Pulse V)) :
    directions (run gs).law = Submodule.span F (Set.range (table gs)) :=
  directions_eq_span _ _ (run_walsh gs)

variable {L : ℕ}

theorem run_hits (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, bitError (run gs).law T w i) = (hits (table gs) T w : ℝ) / 2 := by
  rw [rank_sum (run gs).law_nonneg (run gs).law_sum (run_spectrum gs),run_directions,hits_eq]

/-- The actual row sampler, under arbitrary stochastic output processing,
is bounded by the average integer count divided by two. -/
theorem trajectory_bound {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y]
    (gs : Ω → List (Pulse (Site L))) (T : Ω → Finset (Site L)) (w : ℕ)
    (K : ∀ a, (↥(T a) → Bool) → Y → ℝ) (hK : ∀ a, Stochastic (K a))
    {u : Ω → ℝ} (hu : ∀ a, 0 ≤ u a) :
    let target := fun a => marginalDist (run (gs a)).law (T a)
    let proposal := fun a => rowSampler (run (gs a)).law (T a) w
    let d := tv (push u (fun a => push (target a) (K a)))
      (push u (fun a => push (proposal a) (K a)))
    let est := mean u (fun a => mean (proposal a) (shortfall (target a) (proposal a)))
    d ≤ est ∧ est ≤ mean u (fun a => (hits (table (gs a)) (T a) w : ℝ) / 2) := by
  intro target proposal d est
  have h := noisy_output_bound (fun a => (run (gs a)).law)
    (fun a => (run (gs a)).law_nonneg) (fun a => (run (gs a)).law_sum) T w K hK hu
  refine ⟨h.1,h.2.trans_eq ?_⟩
  exact congrArg (mean u) (funext fun a => run_hits (gs a) (T a) w)

end
end Paper.Empirical.Binary
