import Paper.ProtocolWeightCounts

/-!
# SM S9. Joint records for TV and XEB

A shot stores its branch indices, the mask, the retained outputs and
the reported bit string after filling lost sites. The TV statistic
uses the first three fields. Summing over the last field gives back
the conditional TV calculation.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Coupled

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical.Patch
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore Paper.RouteEstimates.Distance
open Paper.ProtocolWeight.Multi FinalLayer
noncomputable section

variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V)

abbrev Lists (A : ∀ r, I r → Type) (B : ℕ) := Cache (Full A) B

abbrev Observation (V : R → Type) [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
    (B : ℕ) := ((R → Branch B) × Record V) × Outcome V

def shot (t : Lists A B) (d : Fin 41) : Observation V B → ℝ :=
  joint (Likelihood.shot (plans M) (atCut M G) loc w γ t d)
    (fun a => restore q a.2.1 a.2.2)

def run (B : ℕ) (m : Fin 41 → ℕ) :=
  Batch.run (caches (plans M) B) m (shot M G loc w γ q)

def tvReport (B : ℕ) (m : Fin 41 → ℕ) (d : Fin 41) :=
  Batch.report (scale (plans M) (B := B)) m d
    (fun t (a : Observation V B) => Likelihood.value (plans M) (atCut M G) loc w d t a.1)

theorem shot_sum (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1) (t : Lists A B) (d : Fin 41) :
    ∑ a, shot M G loc w γ q t d a = 1 :=
  joint_sum (Likelihood.shot_sum _ _ _ _ _ t d)
    (fun a => (restore_stochastic hq a.2.1).2 a.2.2)

theorem run_normalized (hγ : ∀ r i, γ r i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1) (B : ℕ) (m : Fin 41 → ℕ) :
    (∀ a, 0 ≤ run M G loc w γ q B m a) ∧ (∑ a, run M G loc w γ q B m a) = 1 := by
  refine ⟨Batch.nonneg (caches_nonneg (plans M)) ?_ m,
    Batch.normalized (caches_sum (plans M) B) (shot_sum M G loc w γ q hq) m⟩
  intro t d
  exact joint_nonneg (joint_nonneg (choose_nonneg (plans M) t)
    (fun _ => draw_nonneg hγ _ loc w)) (fun a => (restore_stochastic hq a.2.1).1 a.2.2)

theorem forget_bits (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1) (t : Lists A B) (d : Fin 41)
    (f : ((R → Branch B) × Record V) → ℝ) :
    mean (shot M G loc w γ q t d) (fun a => f a.1) =
      mean (Likelihood.shot (plans M) (atCut M G) loc w γ t d) f := by
  rw [shot,joint_mean _ _ (fun a _ => f a)]
  exact congrArg (mean _) (funext fun a =>
    constant_mean ((restore_stochastic hq a.2.1).2 a.2.2) (f a))

theorem tv_mean (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    mean (run M G loc w γ q B m) (tvReport M G loc w B m d) = targetTV M G loc w γ d := by
  rw [← tv_prefix M G loc w γ hG hd hB hm,run,tvReport,
    Batch.expectation _ (shot_sum M G loc w γ q hq) _ d hm,
    distanceLaw,distanceScore,Likelihood.run,Likelihood.estimateTV,
    Batch.expectation _ (Likelihood.shot_sum _ _ _ _ _) _ d hm]
  exact congrArg (mean _) (funext fun t => congrArg (scale (plans M) t * ·)
    (forget_bits M G loc w γ q hq t d _))

end
end Paper.ProtocolWeight.Coupled
