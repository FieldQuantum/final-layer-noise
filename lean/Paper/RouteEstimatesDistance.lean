import Paper.RouteEstimatesLikelihood

/-!
# SM S9. Expected conditional TV of a shared-trajectory run

A batch caches n full-depth trajectories per patch and takes m d shots
at depth d. The target is the mean conditional TV. Its expectation
bounds the TV between the two modeled noise-averaged laws.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Distance

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional Paper.Empirical.Patch Paper.Circuit
open Paper.Heterogeneous FinalLayer
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ} {γ : Rates V}
  {X : R → Type} [∀ r, DecidableEq (X r)] [∀ r, Fintype (X r)]
  {p : ∀ r, X r → ℝ} {z : ∀ r, X r} {n : ℕ}
  {D : Type} [DecidableEq D] [Fintype D] {m : D → ℕ}

variable (G : D → (∀ r, X r) → List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (w : ℕ)

def run (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (n : ℕ) (m : D → ℕ) (γ : Rates V) :=
  Draw.batch p z n m (fun d x => draw (G d x) loc γ w)

def statistic (n : ℕ) (m : D → ℕ) (d : D) :=
  Draw.score n m d (fun a : Draw.Shot X (Record V) => loss (G d a.1) loc w a.2)

theorem normalized (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (m : D → ℕ)
    (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ a, 0 ≤ run G loc w p z n m γ a) ∧ (∑ a, run G loc w p z n m γ a) = 1 :=
  ⟨Draw.batch_nonneg hp hz (fun d x => draw_nonneg hγ (G d x) loc w) n m,
   Draw.batch_sum sp hz hn (fun d x => draw_sum (G d x) loc γ w) m⟩

theorem expectation (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (d : D) (hm : 0 < m d) (γ : Rates V) :
    mean (run G loc w p z n m γ) (statistic G loc w n m d) =
      mean (product p) (fun x => estimate (G d x) loc γ w) := by
  unfold run statistic
  rw [Draw.batch_mean hp sp hz hn (fun d x => draw_sum (G d x) loc γ w) d hm]
  exact congrArg (mean (product p)) (funext fun x => loss_mean (G d x) loc γ w)

theorem expectation_tv (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (d : D) (hm : 0 < m d) (γ : Rates V) :
    mean (run G loc w p z n m γ) (statistic G loc w n m d) =
      mean (product p) (fun x => mean (masks γ) (fun S =>
        tv (exactLaw (G d x) (keep S)) (proposed (G d x) loc (keep S) w))) := by
  simp only [expectation G loc w hp sp hz hn d hm,estimate,conditional_mean]

theorem model_bound (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (d : D) (hm : 0 < m d)
    (e₀ e₁ : Rates V) (h : ∀ r i, 0 ≤ e₀ r i ∧ 0 ≤ e₁ r i ∧ e₀ r i + e₁ r i ≤ 1) :
    let γ := fun r => discard (e₀ r) (e₁ r)
    let q := fun r => fillZero (e₀ r) (e₁ r)
    tv (push (product p) (fun x => target (G d x) γ q))
        (push (product p) (fun x => sample (G d x) loc γ q w)) ≤
      mean (run G loc w p z n m γ) (statistic G loc w n m d) := by
  intro γ q
  rw [expectation G loc w hp sp hz hn d hm]
  exact estimate_bound (nonneg_product hp) (G d) loc e₀ e₁ h w

def cacheMean (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (γ : Rates V)
    (d : D) (t : Draw.Cache X n) :=
  mean (Draw.choose p z t) fun x => estimate (G d x) loc γ w

theorem cross_depth (sp : ∀ r, ∑ x, p r x = 1) (hz : ∀ r, p r (z r) < 1)
    (hn : 0 < n) {d e : D} (hne : d ≠ e) (hd : 0 < m d) (he : 0 < m e) (γ : Rates V) :
    covariance (run G loc w p z n m γ) (statistic G loc w n m d) (statistic G loc w n m e) =
      covariance (Draw.cache p z n) (cacheMean G loc w p z γ d)
        (cacheMean G loc w p z γ e) := by
  unfold run statistic
  rw [Draw.batch_covariance sp hz hn (fun d x => draw_sum (G d x) loc γ w) hne hd he]
  have eq (i : D) (t : Draw.Cache X n) :
      mean (Draw.law p z (fun d x => draw (G d x) loc γ w) t i)
        (fun a => loss (G i a.1) loc w a.2) = cacheMean G loc w p z γ i t := by
    rw [Draw.law,joint_mean _ _ (fun x => loss (G i x) loc w)]
    simp only [loss_mean,cacheMean]
  simp_rw [eq]

end
end Paper.RouteEstimates.Distance
