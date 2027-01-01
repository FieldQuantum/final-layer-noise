import Paper.ReleasePatchDeterministic
import Paper.ReleasePatchScores
import Paper.EmpiricalGeneratorCX

/-!
# SM S10. Removing crossing gates can erase all distinguishability

Use one qubit per patch, apply X on wire i, then apply a CNOT on i,j.
The two full circuits differ only in which end of this crossing gate
is the control. Deleting crossing gates keeps the same X in both cases.
Consequently even agreement of the entire partitioned output law gives
no general TV upper bound below one for the full circuits. This example
needs neither a noisy readout nor an approximation error.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch.Deletion

open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Empirical
open Paper.Empirical.Patch Paper.Empirical.Binary.Generator
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {i j : R} {L M : ℕ}

/-- Each wire is its own patch. Every two-wire instruction crosses a cut. -/
def cut (gs : List (Local R)) : List (Instruction (fun _ : R => Unit)) :=
  gs.filterMap fun g => match g with
    | .single r U => some ⟨r,.single () U⟩
    | .pair _ _ _ _ => none

/-- Both orientations use the same two-qubit unitary. -/
def circuit (h : i ≠ j) (forward : Bool) : List (Local R) :=
  [.single i pauliXGate, if forward then .pair i j h CX else .pair j i h.symm CX]

def full (gs : List (Local R)) := bornProb (gs.foldl action (ketZero R))

def first (i : R) : R → Bool := fun k => decide (k = i)

def both (i j : R) : R → Bool := fun k => decide (k = i ∨ k = j)

private theorem flip_amp (i : R) (x : Config R)
    (hi : x i = 1) (ho : ∀ k, k ≠ i → x k = 0) :
    applySingle i pauliXGate (ketZero R) x = 1 := by
  have h : Function.update x i 0 = fun _ => (0 : Qubit) := by
    funext k
    by_cases hk : k = i
    · subst k
      exact Function.update_self _ _ _
    exact (Function.update_of_ne hk _ _).trans (ho k hk)
  simp [applySingle,pauliXGate,pauli,ketZero,Fin.sum_univ_two,hi,h]

omit [Fintype R] in
private theorem control (i j : R) (ψ : State R) (x : Config R) :
    applyGate (i,j) CX ψ x =
      ψ (Function.update (Function.update x j (x j + x i)) i (x i)) := by
  have he (a b : EdgeSpace) : CX.val a b = if b = cx a then 1 else 0 := rfl
  simp [applyGate,he,cx]

private theorem full_point (gs : List (Local R)) (x : R → Bool)
    (h : gs.foldl action (ketZero R) (configBoolEquiv R x) = 1) :
    full gs = point x := by
  apply eq_point (bornProb_nonneg _) (bornProb_sum _ (by rw [local_norm,ketZero_normSq]))
  simp [bornProb,h]

theorem forward (h : i ≠ j) : full (circuit h true) = point (both i j) := by
  apply full_point
  simp only [circuit,if_true,List.foldl_cons,List.foldl_nil,action,control]
  refine flip_amp i _ ?_ ?_
  · simp [configBoolEquiv,both,boolToQubit]
  intro k hk
  by_cases hj : k = j
  · subst k
    simp [hk,configBoolEquiv,both,boolToQubit]
  simp [hk,hj,configBoolEquiv,both,boolToQubit]

theorem reverse (h : i ≠ j) : full (circuit h false) = point (first i) := by
  apply full_point
  simp only [circuit,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,action,control]
  refine flip_amp i _ ?_ ?_
  · simp [h,h.symm,configBoolEquiv,first,boolToQubit]
  intro k hk
  by_cases hj : k = j
  · subst k
    simp [hk,configBoolEquiv,first,boolToQubit]
  simp [hk,hj,configBoolEquiv,first,boolToQubit]

/-- There is no measurement noise in either full distribution. -/
theorem full_tv (h : i ≠ j) :
    tv (full (circuit h true)) (full (circuit h false)) = 1 := by
  rw [forward,reverse]
  apply point_tv
  intro he
  have := congrFun he j
  simp [both,first,h.symm] at this

/-- Tuple of bits after deletion, indexed by patch and its only site. -/
def record (i : R) : Outcome (fun _ : R => Unit) := fun r _ => first i r

omit [Fintype R] in
theorem cut_law (h : i ≠ j) (b : Bool) (r : R) :
    bornProb (patchState (cut (circuit h b)) r) = point (record i r) := by
  apply eq_point (bornProb_nonneg _) (patch_sum _ _)
  have hc : cut (circuit h b) = [⟨i,.single () pauliXGate⟩] := by cases b <;> rfl
  rw [hc]
  by_cases hr : i = r
  · subst r
    have hm : patchState (V := fun _ : R => Unit) [⟨i,.single () pauliXGate⟩] i =
        applySingle () pauliXGate (ketZero Unit) := by
      simp [patchState,Patch.restrict,action]
    rw [bornProb,hm,flip_amp () (configBoolEquiv Unit (record i i)) (by simp [configBoolEquiv,record,first,boolToQubit])
      (by intro k hk; exact (hk (Subsingleton.elim _ _)).elim)]
    simp
  simp [bornProb,patchState,Patch.restrict,hr,ketZero,funext_iff,configBoolEquiv,
    record,first,boolToQubit,Ne.symm hr]

/-- SM 3011. Reversing one crossing gate changes the full law by TV one.
After deletion, both the target and the actual window sampler return
the same deterministic record. Each supported positive-length batch has
product XEB one and the conditional TV estimator has mean zero. -/
theorem removed_gate (h : i ≠ j) (loc : ∀ _ : R, Unit ↪ Site L)
    (w : ℕ) (hm : 0 < M) :
    let γ : Rates (fun _ : R => Unit) := fun _ _ => 0
    let q : Rates (fun _ : R => Unit) := fun _ _ => 1/2
    tv (full (circuit h true)) (full (circuit h false)) = 1 ∧
    cut (circuit h true) = cut (circuit h false) ∧
    ∀ b, let gs := cut (circuit h b)
         target gs γ q = point (record i) ∧
         sample gs loc γ q w = point (record i) ∧
         estimate gs loc γ w = 0 ∧
         ∀ xs : Fin M → Outcome (fun _ : R => Unit),
           ObservableMean.iid (sample gs loc γ q w) xs ≠ 0 → scores gs xs = 1 := by
  intro γ q
  refine ⟨full_tv h,rfl,fun b => ?_⟩
  intro gs
  have hp : target gs γ q = point (record i) := no_discard (cut_law h b) q
  obtain ⟨hq,he⟩ := deterministic (cut_law h b) loc w γ q
  have hs : sample gs loc γ q w = point (record i) := hq.trans hp
  refine ⟨hp,hs,he,?_⟩
  intro xs hx
  rw [hs,iid_point] at hx
  have hxs : xs = fun _ => record i := by
    by_contra hn
    exact hx (if_neg hn)
  rw [hxs,scores]
  refine prod_eq_one fun r _ => ?_
  have hr : bornProb (patchState gs r) = point (record i r) := cut_law h b r
  have hn : (M : ℝ) ≠ 0 := by positivity
  norm_num [xeb,hr,point,div_mul_cancel₀ _ hn]

end
end Paper.ReleasePatch.Deletion
