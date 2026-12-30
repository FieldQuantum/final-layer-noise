import Paper.RouteEstimatesPrograms

/-!
# SM S9. Sycamore conditional TV with one shared cache

The independent replay uses three patches, four conditional trajectories
per patch, a five-row window, symmetric 1.3 percent assignment errors
and 100000 fresh draws per displayed depth. The same cached paths serve
all requested depths. Unused depths can have zero shots.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Distance

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional Paper.Empirical.Patch Paper.Circuit
open Paper.RouteEstimates.Sycamore
noncomputable section

variable {V : Fin 3 → Type} [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ}
  {I : Fin 3 → Type} [∀ r, DecidableEq (I r)] [∀ r, Fintype (I r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  {layer : ∀ r, I r → Fin 81} {p : ∀ r i, A r i → ℝ} {z : ∀ r, Full A r}
  {m : Fin 41 → ℕ}

def readout (V : Fin 3 → Type) : Rates V := fun _ _ => 0.026

def atCut (G : ∀ r, Schedule (A r) (layer r) (V r)) (d : Fin 41) (x : ∀ r, Full A r) :=
  programs G d (fun r => portion (cuts layer d r) (x r))

variable (G : ∀ r, Schedule (A r) (layer r) (V r)) (loc : ∀ r, V r ↪ Site L)

theorem sycamore_normalized (hp : ∀ r i a, 0 ≤ p r i a)
    (sp : ∀ r i, ∑ a, p r i a = 1) (hz : ∀ r, product (p r) (z r) < 1) (m : Fin 41 → ℕ) :
    let q := run (atCut G) loc 5 (fun r => product (p r)) z 4 m (readout V)
    (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) :=
  normalized (atCut G) loc 5 (fun r => nonneg_product (hp r))
    (fun r => sum_product (sp r)) hz (by decide) m (by intros; norm_num [readout])

theorem sycamore_mean (hp : ∀ r i a, 0 ≤ p r i a)
    (sp : ∀ r i, ∑ a, p r i a = 1) (hz : ∀ r, product (p r) (z r) < 1)
    (d : Fin 41) (hm : m d = 100000) :
    let q := run (atCut G) loc 5 (fun r => product (p r)) z 4 m (readout V)
    let u := product (fun r => product (portion (cuts layer d r) (p r)))
    mean q (statistic (atCut G) loc 5 4 m d) =
      mean u (fun x => mean (masks (readout V)) (fun S =>
        FinalLayer.tv (exactLaw (programs G d x) (keep S))
          (proposed (programs G d x) loc (keep S) 5))) := by
  intro q u
  have hd : 0 < m d := by omega
  refine (expectation_tv (atCut G) loc 5 (fun r => nonneg_product (hp r))
    (fun r => sum_product (sp r)) hz (by decide) d hd (readout V)).trans ?_
  exact prefix_joint p sp (cuts layer d) fun x =>
    mean (masks (readout V)) (fun S => FinalLayer.tv (exactLaw (programs G d x) (keep S))
      (proposed (programs G d x) loc (keep S) 5))

theorem sycamore_cross (sp : ∀ r i, ∑ a, p r i a = 1)
    (hz : ∀ r, product (p r) (z r) < 1) {d e : Fin 41} (hne : d ≠ e)
    (hd : m d = 100000) (he : m e = 100000) :
    let w := fun r => product (p r)
    let q := run (atCut G) loc 5 w z 4 m (readout V)
    let f := statistic (atCut G) loc 5 4 m
    let g := cacheMean (n := 4) (atCut G) loc 5 w z (readout V)
    covariance q (f d) (f e) = covariance (Draw.cache w z 4) (g d) (g e) :=
  cross_depth (atCut G) loc 5 (fun r => sum_product (sp r)) hz (by decide) hne
    (show 0 < m d by omega) (show 0 < m e by omega) (readout V)

end
end Paper.RouteEstimates.Distance
