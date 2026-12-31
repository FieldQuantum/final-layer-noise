import Paper.EmpiricalPatchEstimate

/-!
# SM S10. A boundary case of the actual patch sampler

At discard rate one the retained alphabet has one element. Deterministic
replacement then gives an exact point mass, with zero conditional shortfall
for every fault record and every window. This endpoint of the mathematical
readout model is used to test what a statistic can imply. It is not an
assumption about any reported device calibration.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Patch
open Paper.ObservableMean
noncomputable section

variable {X : Type} [DecidableEq X]

/-- Point mass on one full string or one record. -/
def point (x : X) (y : X) : ℝ := if y = x then 1 else 0

theorem point_tv [Fintype X] {x y : X} (h : x ≠ y) :
    tv (point x) (point y) = 1 := by
  have e (a : X) : |point x a - point y a| = point x a + point y a := by
    by_cases hx : a = x
    · subst a
      simp [point,h]
    by_cases hy : a = y
    · subst a
      simp [point,h.symm]
    simp [point,hx,hy]
  rw [tv]
  simp_rw [e]
  norm_num [sum_add_distrib,point]

theorem iid_point {M : ℕ} (x : X) :
    (iid (point x) : (Fin M → X) → ℝ) = point (fun _ => x) := by
  funext xs
  simp [iid,point,prod_boole,funext_iff]

variable {R : Type} [DecidableEq R] [Fintype R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ}

/-- Replacement emits the corresponding bit with probability one. -/
def resetBias (x : Outcome V) : Rates V := fun r i => if x r i then 0 else 1

private theorem all_masks (f : Mask V → ℝ) :
    mean (masks (V := V) (fun _ _ => 1)) f = f (fun _ => univ) := by
  rw [mean, sum_eq_single (fun _ => univ)]
  · simp [masks,weight]
  · intro S _ hs
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hs
    obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_of_forall hr)
    have hz : weight (fun _ => 1) (S r) = 0 :=
      mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hi⟩) (sub_self _))
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ r) hz) _
  · exact fun h => (h (mem_univ _)).elim

private abbrev EmptyOutput (V : R → Type) [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] :=
  ∀ r, ↥(keep (V := V) (fun _ => univ) r) → Bool

private theorem empty_mass (P : EmptyOutput V → ℝ) (hs : ∑ z, P z = 1) (z : EmptyOutput V) :
    P z = 1 := by
  rw [← hs, sum_eq_single z]
  · intro y _ hy
    exfalso
    apply hy
    funext r i
    have hi := i.property
    simp [keep] at hi
  · exact fun h => (h (mem_univ _)).elim

private theorem restore_empty (P : EmptyOutput V → ℝ) (hs : ∑ z, P z = 1)
    (x y : Outcome V) :
    push P (restore (resetBias x) (fun _ => univ)) y = point x y := by
  rw [restore_value, empty_mass P hs, one_mul]
  have h (r : R) (i : V r) : bit (resetBias x r i) (y r i) =
      if y r i = x r i then 1 else 0 := by
    unfold resetBias bit
    cases x r i <;> cases y r i <;> simp
  simp only [h,prod_boole,mem_univ,forall_const,point,funext_iff]

/-- The ideal and proposed patch laws, and the conditional estimator, are
all evaluated for the very same circuit, mask law and readout parameters. -/
theorem reset (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (w : ℕ)
    (x : Outcome V) :
    let γ : Rates V := fun _ _ => 1
    target gs γ (resetBias x) = point x ∧
    sample gs loc γ (resetBias x) w = point x ∧
    estimate gs loc γ w = 0 := by
  intro γ
  rw [target_eq]
  refine ⟨?_,?_,?_⟩
  · funext y
    exact (all_masks (V := V) (fun S =>
      push (exactLaw gs (keep S)) (restore (resetBias x) S) y)).trans
        (restore_empty _ (exact_sum gs _) x y)
  · funext y
    exact (all_masks (V := V) (fun S =>
      push (proposed gs loc (keep S) w) (restore (resetBias x) S) y)).trans
        (restore_empty _ (proposed_sum gs loc _ w) x y)
  · rw [estimate, all_masks, conditional_mean]
    simp only [tv, empty_mass _ (exact_sum gs _), empty_mass _ (proposed_sum gs loc _ w),
      sub_self, abs_zero, sum_const_zero, zero_div]

/-- A normalized distribution over fault trajectories does not alter the
endpoint example. Trajectories may couple all the different patches. -/
theorem reset_mixture {Ω : Type} [Fintype Ω] {u : Ω → ℝ} (su : ∑ a, u a = 1)
    (gs : Ω → List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (w : ℕ)
    (x : Outcome V) :
    let γ : Rates V := fun _ _ => 1
    push u (fun a => target (gs a) γ (resetBias x)) = point x ∧
    push u (fun a => sample (gs a) loc γ (resetBias x) w) = point x ∧
    mean u (fun a => estimate (gs a) loc γ w) = 0 := by
  have h := fun a => reset (gs a) loc w x
  intro γ
  refine ⟨?_,?_,?_⟩
  · funext y
    simp only [γ,push,fun a => (h a).1,← sum_mul,su,one_mul]
  · funext y
    simp only [γ,push,fun a => (h a).2.1,← sum_mul,su,one_mul]
  · simp only [γ,mean,fun a => (h a).2.2,mul_zero,sum_const_zero]

end
end Paper.ReleasePatch
