import Paper.EmpiricalPatchReadout

/-!
# SM S9. Mean conditional TV for the calibrated patch sampler

These statements use the actual independent patch states, physical row
placements, and different assignment errors at each site. All gates
including fixed faults may depend on the sampled fault trajectory.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.ObservableMean Paper.Heterogeneous
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ}

abbrev Mask (V : R → Type) := ∀ r, Finset (V r)
abbrev Rates (V : R → Type) := ∀ r, V r → ℝ
abbrev Outcome (V : R → Type) := ∀ r, V r → Bool

def keep (S : Mask V) : Mask V := fun r => univ \ S r

def masks (γ : Rates V) (S : Mask V) := ∏ r, weight (γ r) (S r)

theorem masks_sum (γ : Rates V) : ∑ S, masks γ S = 1 :=
  patch_normalized (fun r => weight (γ r)) (fun r => weight_sum (γ r))

omit [DecidableEq R] in
theorem masks_nonneg {γ : Rates V} (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1)
    (S : Mask V) : 0 ≤ masks γ S :=
  prod_nonneg fun r _ => weight_nonneg (hγ r) _

def restore (q : Rates V) (S : Mask V) (z : ∀ r, ↥(keep S r) → Bool)
    (y : Outcome V) := ∏ r, fill (q r) (S r) (z r) (y r)

theorem restore_stochastic {q : Rates V} (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (S : Mask V) : Stochastic (restore q S) := by
  constructor
  · intro z y
    exact prod_nonneg fun r _ => (fill_stochastic (hq r) (S r)).1 (z r) (y r)
  · intro z
    exact patch_normalized (fun r => fill (q r) (S r) (z r))
      (fun r => (fill_stochastic (hq r) (S r)).2 (z r))

theorem restore_value (q : Rates V) (S : Mask V) (P : (∀ r, ↥(keep S r) → Bool) → ℝ)
    (y : Outcome V) :
    push P (restore q S) y = P (fun r => Sampler.restrict (keep S r) (y r)) *
      ∏ r, ∏ i ∈ S r, bit (q r i) (y r i) := by
  rw [push,sum_eq_single (fun r => Sampler.restrict (keep S r) (y r))]
  · simp [restore,keep,fill_value]
  · intro z _ hz
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hz
    exact mul_eq_zero_of_right _
      (prod_eq_zero (mem_univ r) ((fill_value (q r) (S r) (z r) (y r)).trans (if_neg hr)))
  · exact fun h => (h (mem_univ _)).elim

/-- The common filling probability cancels for every outcome that can
be sampled. The formula requires no condition on zeros of the target. -/
theorem restore_cancel (q : Rates V) (S : Mask V) (P Q : (∀ r, ↥(keep S r) → Bool) → ℝ)
    (y : Outcome V) (hy : push Q (restore q S) y ≠ 0) :
    shortfall (push P (restore q S)) (push Q (restore q S)) y =
      shortfall P Q (fun r => Sampler.restrict (keep S r) (y r)) := by
  rw [restore_value] at hy
  rw [shortfall,restore_value,restore_value,mul_div_mul_right _ _ (right_ne_zero_of_mul hy)]
  rfl

def proposed (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (T : Mask V) (w : ℕ) (z : ∀ r, ↥(T r) → Bool) : ℝ :=
  ∏ r, proposal (bornProb (patchState gs r)) (loc r) (T r) w (z r)

theorem proposed_nonneg (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (T : Mask V) (w : ℕ) (z : ∀ r, ↥(T r) → Bool) : 0 ≤ proposed gs loc T w z :=
  prod_nonneg fun _ _ => proposal_nonneg (bornProb_nonneg _) _ _ _ _

theorem proposed_sum (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (T : Mask V) (w : ℕ) : ∑ z, proposed gs loc T w z = 1 :=
  patch_normalized (fun r => proposal (bornProb (patchState gs r)) (loc r) (T r) w)
    (fun r => proposal_sum (bornProb_nonneg _) (patch_sum gs r) _ _ _)

theorem conditional_mean (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (T : Mask V) (w : ℕ) :
    mean (proposed gs loc T w) (shortfall (exactLaw gs T) (proposed gs loc T w)) =
      tv (exactLaw gs T) (proposed gs loc T w) :=
  likelihood_tv (exact_nonneg gs T) (proposed_nonneg gs loc T w)
    (exact_sum gs T) (proposed_sum gs loc T w)

def target (gs : List (Instruction V)) (γ q : Rates V) (y : Outcome V) : ℝ :=
  ∏ r, push (bornProb (patchState gs r)) (productKernel (γ r) (q r)) (y r)

theorem target_eq (gs : List (Instruction V)) (γ q : Rates V) :
    target gs γ q = push (masks γ) (fun S => push (exactLaw gs (keep S)) (restore q S)) := by
  funext y
  simp only [target,exact_mask]
  unfold push
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib]
  congr 1
  simp only [exactLaw,restore,← prod_mul_distrib]
  exact Fintype.prod_sum _

def sample (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (γ q : Rates V) (w : ℕ) :=
  push (masks γ) (fun S => push (proposed gs loc (keep S) w) (restore q S))

def estimate (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (γ : Rates V) (w : ℕ) :=
  mean (masks γ) fun S =>
    mean (proposed gs loc (keep S) w) (shortfall (exactLaw gs (keep S)) (proposed gs loc (keep S) w))

theorem estimate_mask {γ q : Rates V} (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1) (gs : List (Instruction V))
    (loc : ∀ r, V r ↪ Site L) (w : ℕ) :
    tv (target gs γ q) (sample gs loc γ q w) ≤ estimate gs loc γ w := by
  rw [target_eq]
  exact likelihood_mixture (masks_nonneg hγ) (fun S => exactLaw gs (keep S))
    (fun S => proposed gs loc (keep S) w) (fun _ => exact_nonneg _ _)
    (fun _ => proposed_nonneg _ _ _ _) (fun _ => exact_sum _ _)
    (fun _ => proposed_sum _ _ _ _) (restore q) (restore_stochastic hq)

/-- The two modeled output laws use the same mixture of fault records.
Directional rates are allowed to vanish at either or both inputs. -/
theorem estimate_bound {Ω : Type} [Fintype Ω] {u : Ω → ℝ} (hu : ∀ a, 0 ≤ u a)
    (gs : Ω → List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (e₀ e₁ : Rates V)
    (h : ∀ r i, 0 ≤ e₀ r i ∧ 0 ≤ e₁ r i ∧ e₀ r i + e₁ r i ≤ 1) (w : ℕ) :
    let γ := fun r => discard (e₀ r) (e₁ r)
    let q := fun r => fillZero (e₀ r) (e₁ r)
    tv (push u (fun a => target (gs a) γ q)) (push u (fun a => sample (gs a) loc γ q w)) ≤
      mean u (fun a => estimate (gs a) loc γ w) := by
  intro γ q
  have hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => (assignment_bounds (h r) i).1
  have hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => (assignment_bounds (h r) i).2
  exact (tv_mix hu _ _).trans (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (estimate_mask hγ hq (gs a) loc w) (hu a))

end
end Paper.Empirical.Patch
