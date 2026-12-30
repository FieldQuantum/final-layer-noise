import Paper.ProtocolWeightLikelihood

/-!
# SM S9. Recovery of mean conditional TV with analytic strata

The full likelihood statistic is unchanged when the Born law of every
patch stays the same. This holds for both marginals and the sliding
window conditionals, including histories of zero mass.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Likelihood

open Finset Paper.ObservableMean Paper.Empirical.Patch Paper.RouteEstimates
open Paper.Empirical.Sharing Paper.Circuit Paper.Heterogeneous FinalLayer
open Paper.ProtocolWeight.Multi
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] {L : ℕ}

theorem estimate_congr {g g' : List (Instruction V)}
    (h : ∀ r, bornProb (patchState g r) = bornProb (patchState g' r))
    (loc : ∀ r, V r ↪ Site L) (γ : Rates V) (w : ℕ) :
    estimate g loc γ w = estimate g' loc γ w := by
  have he (T : Mask V) : exactLaw g T = exactLaw g' T := by
    funext x
    exact prod_congr rfl fun r _ => by rw [h r]
  have hp (T : Mask V) : proposed g loc T w = proposed g' loc T w := by
    funext x
    exact prod_congr rfl fun r _ => by rw [h r]
  simp_rw [estimate,he,hp]

variable {D : Type} [Fintype D] [DecidableEq D]
  {X : R → Type} [∀ r, Fintype (X r)] [∀ r, DecidableEq (X r)]
  {B : ℕ} {m : D → ℕ}
  (P : ∀ r, Plan (X r)) (G : D → (∀ r, X r) → List (Instruction V))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ : Rates V)

def Invariant (d : D) := ∀ x r, bornProb (patchState (G d (collapsed P x)) r) =
  bornProb (patchState (G d x) r)

theorem mean_tv (hB : 0 < B) (d : D) (hm : 0 < m d) (hi : Invariant P G d) :
    mean (run P G loc w γ B m) (estimateTV P G loc w B m d) =
      mean (original P) (fun x => mean (masks γ) (fun S =>
        tv (exactLaw (G d x) (keep S)) (proposed (G d x) loc (keep S) w))) := by
  rw [estimate_mean P G loc w γ hB d hm (fun x => estimate_congr (hi x) loc γ w)]
  simp_rw [estimate,conditional_mean]

theorem modeled_bound (hB : 0 < B) (d : D) (hm : 0 < m d) (hi : Invariant P G d)
    (e₀ e₁ : Rates V) (h : ∀ r i, 0 ≤ e₀ r i ∧ 0 ≤ e₁ r i ∧ e₀ r i + e₁ r i ≤ 1) :
    let rates := fun r => discard (e₀ r) (e₁ r)
    let q := fun r => fillZero (e₀ r) (e₁ r)
    tv (push (original P) (fun x => target (G d x) rates q))
        (push (original P) (fun x => sample (G d x) loc rates q w)) ≤
      mean (run P G loc w rates B m) (estimateTV P G loc w B m d) := by
  intro rates q
  rw [estimate_mean P G loc w rates hB d hm (fun x => estimate_congr (hi x) loc rates w)]
  exact estimate_bound (nonneg_product (fun r => (P r).nonneg)) (G d) loc e₀ e₁ h w

def givenCache (d : D) (t : Cache X B) :=
  scale P t * mean (choose P t) (fun b => estimate (G d (selected P t b)) loc γ w)

theorem cross_depth (B : ℕ) {d e : D} (hne : d ≠ e) (hd : 0 < m d) (he : 0 < m e) :
    covariance (run P G loc w γ B m) (estimateTV P G loc w B m d)
      (estimateTV P G loc w B m e) =
    covariance (caches P B) (givenCache P G loc w γ d) (givenCache P G loc w γ e) := by
  rw [run,estimateTV,estimateTV,Batch.cross (caches_sum P B) (shot_sum P G loc w γ)
    _ hne hd he]
  simp_rw [shot_mean]
  rfl

end
end Paper.ProtocolWeight.Likelihood
