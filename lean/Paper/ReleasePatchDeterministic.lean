import Paper.ReleasePatchReset

/-!
# SM S10. Sampling a deterministic patch circuit

Every retained prefix encountered on the unique string has mass one.
Hence all windows, including empty ones, predict its next bit exactly.
This supplies a zero-readout case for the gate deletion example.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Circuit Paper.Empirical.Patch Paper.ObservableMean
open Paper.Sampler Paper.Heterogeneous
noncomputable section

theorem eq_point {X : Type} [Fintype X] [DecidableEq X] {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) {x : X} (hx : p x = 1) :
    p = point x := by
  funext y
  by_cases h : y = x
  · simp [point,h,hx]
  rw [point,if_neg h]
  have hs : ∑ a ∈ univ.erase x, p a = 0 := by
    have e := sum_erase_add univ p (mem_univ x)
    rw [sp,hx] at e
    linarith
  exact le_antisymm ((single_le_sum (fun a _ => hp a)
    (mem_erase.mpr ⟨h,mem_univ y⟩)).trans_eq hs) (hp y)

private theorem prefix_one {X : Type} [DecidableEq X] [Fintype X]
    (x : X → Bool) {T A : Finset X} (h : A ⊆ T) :
    marginalOn (point x) A (pad T (Sampler.restrict T x)) = 1 := by
  have ha : agreeOn A (pad T (Sampler.restrict T x)) x := by
    intro i hi
    simp [pad,Sampler.restrict,h hi]
  simp [marginalOn,point,ha]

private theorem proposal_one {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}
    (x : X → Bool) (e : X ↪ Site L) (T : Finset X) (w : ℕ) :
    proposal (point x) e T w (Sampler.restrict T x) = 1 := by
  refine prod_eq_one fun i hi => ?_
  have h : window e T w i ⊆ T := filter_subset _ _
  have hp : ∀ z, 0 ≤ point x z := fun z => by unfold point; split <;> norm_num
  have he := marginalOn_mul_condBitOn hp (window e T w i) i (pad T (Sampler.restrict T x))
  rw [prefix_one x h,prefix_one x (insert_subset hi h),one_mul] at he
  exact he

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ}

/-- Equality holds on the whole retained alphabet for every mask. -/
theorem deterministic_proposal {gs : List (Instruction V)} {x : Outcome V}
    (hx : ∀ r, bornProb (patchState gs r) = point (x r))
    (loc : ∀ r, V r ↪ Site L) (w : ℕ) (T : Mask V) :
    proposed gs loc T w = exactLaw gs T := by
  let z := fun r => Sampler.restrict (T r) (x r)
  have hq : proposed gs loc T w z = 1 := by
    refine prod_eq_one fun r _ => ?_
    rw [hx r]
    exact proposal_one _ _ _ _
  have hp : exactLaw gs T z = 1 := by
    refine prod_eq_one fun r _ => ?_
    rw [hx r]
    exact prefix_one _ Subset.rfl
  exact (eq_point (proposed_nonneg gs loc T w) (proposed_sum gs loc T w) hq).trans
    (eq_point (exact_nonneg gs T) (exact_sum gs T) hp).symm

/-- Window sampling adds zero error for a deterministic basis state.
The readout biases and discard rates may vary over the register. -/
theorem deterministic {gs : List (Instruction V)} {x : Outcome V}
    (hx : ∀ r, bornProb (patchState gs r) = point (x r))
    (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V) :
    sample gs loc γ q w = target gs γ q ∧ estimate gs loc γ w = 0 := by
  have he := deterministic_proposal hx loc w
  constructor
  · rw [target_eq,sample]
    simp only [he]
  · simp only [estimate,conditional_mean]
    simp [he,tv,mean]

/-- With zero discard the full noisy output is the original point mass. -/
theorem no_discard {gs : List (Instruction V)} {x : Outcome V}
    (hx : ∀ r, bornProb (patchState gs r) = point (x r)) (q : Rates V) :
    target gs (fun _ _ => 0) q = point x := by
  funext y
  simp only [target,hx,push,point,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true]
  simp [productKernel,localKernel,prod_boole,funext_iff,eq_comm]

end
end Paper.ReleasePatch
