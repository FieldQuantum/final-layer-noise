import Paper.ProtocolWeightTV
import Paper.ProtocolWeightPrograms

/-!
# SM S9. Weighted conditional TV at every prefix

The analytic stratum and the conditioning event use the deepest
circuit. The expectation on the right uses the original independent
fault laws only through the requested cut. This works even when the
patches have different numbers of locations.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical.Patch
open Paper.Empirical.Conditional Paper.RouteEstimates Paper.RouteEstimates.Sycamore
open Paper.ProtocolWeight.Multi FinalLayer
noncomputable section

variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ : Rates V)

def plans (r : R) := (M r).plan

theorem invariant (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth) :
    Likelihood.Invariant (plans M) (atCut M G) d := by
  intro x r
  rw [patch_atCut,patch_atCut]
  exact (M r).collapse_born (G r) (hG r) (hd r) (x r)

def distanceLaw (B : ℕ) (m : Fin 41 → ℕ) :=
  Likelihood.run (plans M) (atCut M G) loc w γ B m

def distanceScore (B : ℕ) (m : Fin 41 → ℕ) (d : Fin 41) :=
  Likelihood.estimateTV (plans M) (atCut M G) loc w B m d

def targetTV (d : Fin 41) :=
  mean (product (fun r => product (portion (sites M d r) (M r).p))) fun x =>
    mean (masks γ) (fun S => tv (exactLaw (programs M G d x) (keep S))
      (proposed (programs M G d x) loc (keep S) w))

theorem distance_normalized (hγ : ∀ r i, γ r i ∈ Set.Icc (0:ℝ) 1)
    (B : ℕ) (m : Fin 41 → ℕ) :
    (∀ a, 0 ≤ distanceLaw M G loc w γ B m a) ∧
      (∑ a, distanceLaw M G loc w γ B m a) = 1 :=
  Likelihood.run_normalized _ _ _ _ _ hγ B m

theorem tv_prefix (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    mean (distanceLaw M G loc w γ B m) (distanceScore M G loc w B m d) =
      targetTV M G loc w γ d := by
  refine (Likelihood.mean_tv (plans M) (atCut M G) loc w γ hB d hm
    (invariant M G hG hd)).trans ?_
  exact Distance.prefix_joint (fun r => (M r).p) (fun r => (M r).total) (sites M d)
    (fun x => mean (masks γ) (fun S => tv (exactLaw (programs M G d x) (keep S))
      (proposed (programs M G d x) loc (keep S) w)))

theorem tv_bound (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d)
    (e₀ e₁ : Rates V) (h : ∀ r i, 0 ≤ e₀ r i ∧ 0 ≤ e₁ r i ∧ e₀ r i + e₁ r i ≤ 1) :
    let rates := fun r => discard (e₀ r) (e₁ r)
    let q := fun r => fillZero (e₀ r) (e₁ r)
    let p := original (plans M)
    tv (push p (fun x => target (atCut M G d x) rates q))
        (push p (fun x => sample (atCut M G d x) loc rates q w)) ≤
      mean (distanceLaw M G loc w rates B m) (distanceScore M G loc w B m d) :=
  Likelihood.modeled_bound (plans M) (atCut M G) loc w hB d hm
    (invariant M G hG hd) e₀ e₁ h

end
end Paper.ProtocolWeight
