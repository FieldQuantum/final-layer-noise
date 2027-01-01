import Paper.ProtocolWeightBatch
import Paper.RouteEstimatesSycamoreTV

/-!
# SM S9. Conditional TV with fresh masks and independent patch branches

A shot consists of the selected branch of each patch, the complete
readout mask and the retained outcomes. It contributes the positive
part of one minus the product of the patch ratios. The product of the
weights multiplies that observation after taking the positive part.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Likelihood

open Finset Paper.ObservableMean Paper.Empirical.Patch Paper.RouteEstimates
open Paper.RouteEstimates.Distance Paper.Circuit Paper.ProtocolWeight.Multi
noncomputable section

variable {R D : Type} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
  {X V : R → Type} [∀ r, Fintype (X r)] [∀ r, DecidableEq (X r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {L B : ℕ} {m : D → ℕ}
  (P : ∀ r, Plan (X r)) (G : D → (∀ r, X r) → List (Instruction V))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ : Rates V)

def shot (t : Cache X B) (d : D) :=
  joint (choose P t) (fun b => draw (G d (selected P t b)) loc γ w)

def run (B : ℕ) (m : D → ℕ) :=
  Batch.run (caches P B) m (shot P G loc w γ)

def value (d : D) (t : Cache X B) (a : (R → Branch B) × Record V) :=
  loss (G d (selected P t a.1)) loc w a.2

def estimateTV (B : ℕ) (m : D → ℕ) (d : D) :=
  Batch.report (scale P (B := B)) m d (value P G loc w d)

omit [Fintype D] [DecidableEq D] in
theorem shot_sum (t : Cache X B) (d : D) : ∑ y, shot P G loc w γ t d y = 1 :=
  joint_sum (choose_sum P t) (fun _ => draw_sum _ loc γ w)

theorem run_normalized (hγ : ∀ r i, γ r i ∈ Set.Icc (0:ℝ) 1) (B : ℕ) (m : D → ℕ) :
    (∀ a, 0 ≤ run P G loc w γ B m a) ∧ (∑ a, run P G loc w γ B m a) = 1 := by
  refine ⟨Batch.nonneg (caches_nonneg P) ?_ m,
    Batch.normalized (caches_sum P B) (shot_sum P G loc w γ) m⟩
  exact fun t _ => joint_nonneg (choose_nonneg P t) (fun _ => draw_nonneg hγ _ loc w)

omit [Fintype D] [DecidableEq D] in
theorem shot_mean (t : Cache X B) (d : D) :
    mean (shot P G loc w γ t d) (value P G loc w d t) =
      mean (choose P t) (fun b => estimate (G d (selected P t b)) loc γ w) := by
  unfold shot value
  rw [joint_mean _ _ (fun b => loss (G d (selected P t b)) loc w)]
  simp_rw [loss_mean]

theorem estimate_mean (hB : 0 < B) (d : D) (hm : 0 < m d)
    (he : ∀ x, estimate (G d (collapsed P x)) loc γ w = estimate (G d x) loc γ w) :
    mean (run P G loc w γ B m) (estimateTV P G loc w B m d) =
      mean (original P) (fun x => estimate (G d x) loc γ w) := by
  rw [run,estimateTV,Batch.expectation _ (shot_sum P G loc w γ) _ d hm]
  simp_rw [shot_mean]
  exact Multi.unbiased P hB (fun x => estimate (G d x) loc γ w) he

end
end Paper.ProtocolWeight.Likelihood
