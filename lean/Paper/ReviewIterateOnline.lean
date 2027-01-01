import Paper.ReviewIterateRow

/-!
# Online row reuse with adaptive choices

The reverse pass uses only earlier rows. During the forward pass the
current bit is selected from the two masses just computed. An outcome can
be selected by any deterministic rule with supplied randomness. The
result coincides with the common-cone queries on the generated history.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Sweep

variable {R : Type} [CommSemiring R] {D : ℕ}

def adaptive (N : ℕ → Bool → Kernel D R) (choose : ℕ → (Bool → R) → Bool)
    (v : Env D R) (k : ℕ) :
    List (Column D R × Env D R) → (ℕ → Bool) × List (Bool → R) × ℕ
  | [] => (fun _ => false,[],0)
  | (c,r) :: cs =>
    let out := fun b => pair (step v (c.test b)) r
    let s := choose k out
    let tail := adaptive N choose (step v (N k s)) (k+1) cs
    (fun j => if j = k then s else tail.1 j,out :: tail.2.1,tail.2.2+1)

def online (N : ℕ → Bool → Kernel D R) (choose : ℕ → (Bool → R) → Bool)
    (v u : Env D R) (cs : List (Column D R)) : (ℕ → Bool) × List (Bool → R) × ℕ :=
  let rev := prepare u cs
  let fwd := adaptive N choose v 0 rev.2.1
  (fwd.1,fwd.2.1,rev.2.2 + fwd.2.2)

variable (N : ℕ → Bool → Kernel D R) (choose : ℕ → (Bool → R) → Bool)

theorem chosen (v : Env D R) (k : ℕ) (cs : List (Column D R × Env D R))
    (j : ℕ) (p : Bool → R) (hp : (adaptive N choose v k cs).2.1[j]? = some p) :
    (adaptive N choose v k cs).1 (k+j) = choose (k+j) p := by
  induction cs generalizing v k j with
  | nil => simp [adaptive] at hp
  | cons c cs ih =>
    obtain ⟨c,r⟩ := c
    cases j with
    | zero =>
      simp only [adaptive,List.getElem?_cons_zero,Option.some.injEq] at hp
      simp [adaptive,← hp]
    | succ j =>
      simp only [adaptive,List.getElem?_cons_succ] at hp
      simp only [adaptive, if_neg (show k + 1 + j ≠ k by omega),
        show k + (j+1) = (k+1)+j by omega]
      exact ih _ _ j hp

variable (u : Env D R) (C C' : ℕ → Column D R)

theorem suffix_free {k n : ℕ} (hf : ∀ j, k ≤ j → j < k+n → (C' j).free = (C j).free) :
    (prepare u ((List.range' k n).map C')).1 = (prepare u ((List.range' k n).map C)).1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have e := ih (k := k+1) (fun j h h' => hf j (by omega) (by omega))
    simp only [List.range'_succ,List.map_cons,prepare,e,hf k le_rfl (by omega)]

theorem visit_adaptive (v : Env D R) (k n : ℕ)
    (hf : ∀ j, k ≤ j → j < k+n → (C' j).free = (C j).free)
    (ht : ∀ j, k ≤ j → j < k+n → (C' j).test = (C j).test)
    (ho : ∀ j, k ≤ j → j < k+n → (C' j).observed =
      N j ((adaptive N choose v k (prepare u ((List.range' k n).map C)).2.1).1 j)) :
    visit v (prepare u ((List.range' k n).map C')).2.1 =
      (adaptive N choose v k (prepare u ((List.range' k n).map C)).2.1).2 := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih =>
    have hk : k < k+(n+1) := by omega
    have e := suffix_free u C C' (n:=n) (k:=k+1)
      (fun j h h' => hf j (by omega) (by omega))
    have o := ho k le_rfl hk
    simp only [List.range'_succ,List.map_cons,prepare,adaptive,if_true] at o
    simp only [List.range'_succ,List.map_cons,prepare,visit,adaptive,e,ht k le_rfl hk,o]
    have he := ih (step v (C' k).observed) (k+1)
      (fun j h h' => hf j (by omega) (by omega)) (fun j h h' => ht j (by omega) (by omega))
    rw [o] at he
    specialize he (fun j h h' => by
      simpa only [List.range'_succ,List.map_cons,prepare,adaptive,if_neg (show j ≠ k by omega)]
        using ho j (by omega) (by omega))
    rw [he]

theorem online_spec (v : Env D R) (L : ℕ)
    (hf : ∀ j, j < L → (C' j).free = (C j).free)
    (ht : ∀ j, j < L → (C' j).test = (C j).test)
    (ho : ∀ j, j < L → (C' j).observed =
      N j ((online N choose v u ((List.range L).map C)).1 j)) :
    (online N choose v u ((List.range L).map C)).2 =
      run v u ((List.range L).map C') := by
  simp only [online,List.range_eq_range'] at ho
  have hv := visit_adaptive N choose u C C' v 0 L
    (fun j _ hj => hf j (by omega)) (fun j _ hj => ht j (by omega))
    (fun j _ hj => ho j (by omega))
  simp only [online,run,List.range_eq_range',hv,(prepare_count _ _).2,List.length_map]

end Paper.ReviewIterate.Sweep

namespace Paper.ReviewIterate.Row

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.TensorChain
open Paper.FinitePrecision (joint)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}
variable (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ) (r : Fin L)
  (x : Site L → Bool) (choose : ℕ → (Bool → ℝ) → Bool)

/-- Replace the target row alone. -/
def write (z : ℕ → Bool) (i : Site L) : Bool :=
  if i.1 = r then z i.2.val else x i

theorem test_congr (y : Site L → Bool) (i k : Fin L) (b : Bool)
    (he : ∀ t, (t,k) ∈ retainedWindow T w (r,i) → x (t,k) = y (t,k)) :
    test U T w r x i b k.val = test U T w r y i b k.val := by
  have ha (t : Fin L) (p : Qubit × Qubit) :
      TensorCost.accept (retainedWindow T w (r,i)) (r,i) x b (t,k) p ↔
      TensorCost.accept (retainedWindow T w (r,i)) (r,i) y b (t,k) p := by
    by_cases h : (t,k) ∈ retainedWindow T w (r,i)
    · simp only [TensorCost.accept,he t h]
    · simp [TensorCost.accept,h]
  funext p q
  simp only [test,Exact.matrix,column,dif_pos k.isLt]
  refine congrArg (· * _) (prod_congr rfl fun t _ => ?_)
  simp only [Exact.boundary,TensorCost.wire,ha]

theorem test_later (z : ℕ → Bool) (i k : Fin L) (h : i ≤ k) (b : Bool) :
    test U T w r (write r x z) i b k.val = test U T w r x i b k.val := by
  apply test_congr
  intro t ht
  have hne : t ≠ r := by
    rintro rfl
    have hp := windowOf_subset_pastOf w (t,i) (mem_inter.mp ht).2
    simp [past_iff,not_lt.mpr h] at hp
  simp [write,hne]

def chosenKernel (j : ℕ) (b : Bool) : Sweep.Kernel (size r w d) ℂ :=
  (columns U T w r (write r x (fun _ => b)) j).observed

def generate : (ℕ → Bool) × List (Bool → ℂ) × ℕ :=
  Sweep.online (chosenKernel U T w r x) (fun j p => choose j (normalize p))
    (Sweep.one _ _) (Sweep.pin _ _) ((List.range L).map (columns U T w r x))

theorem generate_spec :
    (generate U T w r x choose).2 =
      scan U T w r (write r x (generate U T w r x choose).1) := by
  apply Sweep.online_spec
  · intro j hj
    exact test_later U T w r x _ (first r) ⟨j,hj⟩ (Nat.zero_le _) false
  · intro j hj
    funext b
    simp only [columns,dif_pos hj]
    exact test_later U T w r x _ ⟨j,hj⟩ ⟨j,hj⟩ le_rfl b
  · intro j hj
    let z := (generate U T w r x choose).1
    exact test_congr U T w r (write r x z) (write r x (fun _ => z j))
      (last r) ⟨j,hj⟩ false (fun _ _ => rfl)

/-- This row can be generated using only the record of preceding rows,
two column visits per position, and a fresh binary selection at each site.
The selection sees the true zero-mass fallback on impossible records. -/
theorem online_row :
    let out := generate U T w r x choose
    out.2.2 = 2*L ∧ ∀ j : Fin L, out.1 j.val = choose j.val
      (condBitOn (born σ L d U) (retainedWindow T w (r,j)) (r,j) (write r x out.1)) := by
  dsimp only
  constructor
  · rw [generate_spec]
    exact (row_steps _ _ _ _ _).2
  intro j
  let z := (generate U T w r x choose).1
  let m := fun b => (joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) (write r x z) b : ℂ)
  have hm : (scan U T w r (write r x z)).1[j.val]? = some m := scan_joint _ _ _ _ _ _
  have he := scan_cond U T w r (write r x z) j
  rw [hm] at he
  have hn : normalize m =
      condBitOn (born σ L d U) (retainedWindow T w (r,j)) (r,j) (write r x z) :=
    Option.some.inj he
  rw [← hn]
  rw [← generate_spec] at hm
  have hc := Sweep.chosen (chosenKernel U T w r x) (fun k p => choose k (normalize p))
    (Sweep.one _ _) 0 (Sweep.prepare (Sweep.pin _ _) ((List.range L).map
      (columns U T w r x))).2.1 j.val m hm
  rwa [Nat.zero_add] at hc

end
end Paper.ReviewIterate.Row
