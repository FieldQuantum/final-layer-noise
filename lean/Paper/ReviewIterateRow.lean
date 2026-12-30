import Paper.ReviewIterateSweep
import Paper.CycleColumnsExact

/-!
# SM S10. A common physical cone for all queries in a row

Retain the cone of the entire final row prefix and the previous window
rows. At columns to the left of a target, one can use the kernel for
the last query, independent of its tested bit. At columns to the right
one can use the kernel for the first query. Both statements are proved
on the physical output projectors before contraction.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Row

open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.Sampler
open Paper.CycleCircuit Paper.TensorChain Paper.CycleColumns
open Paper.FinitePrecision (joint)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}

theorem past_iff (y r k j : Fin L) : (y,k) ∈ pastOf (r,j) ↔ y < r ∨ y = r ∧ k < j := by
  simp only [pastOf,mem_filter,mem_univ,true_and]
  change y.val*L + k.val < r.val*L + j.val ↔ _
  rcases lt_trichotomy y r with h | h | h
  · have ht := Nat.mul_le_mul_right L (show y.val+1 ≤ r.val from h)
    rw [Nat.succ_mul] at ht
    omega
  · subst y
    omega
  · have ht := Nat.mul_le_mul_right L (show r.val+1 ≤ y.val from h)
    rw [Nat.succ_mul] at ht
    omega

def last (r : Fin L) : Fin L := ⟨L-1,by have := r.isLt; omega⟩
def first (r : Fin L) : Fin L := ⟨0,by have := r.isLt; omega⟩

variable (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ) (r : Fin L) (x : Site L → Bool)

theorem window_subset (j : Fin L) :
    insert (r,j) (retainedWindow T w (r,j)) ⊆
      insert (r,last r) (retainedWindow univ w (r,last r)) := by
  rintro ⟨y,k⟩ hv
  simp only [mem_insert,retainedWindow,mem_inter,mem_univ,true_and,windowOf,mem_filter,
    past_iff,Prod.mk.injEq,last,Fin.ext_iff,Fin.lt_def] at hv ⊢
  omega

def common : Exact.Physical L d := physical U univ w (r,last r)

theorem joint_common (j : Fin L) (s : Bool) :
    joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) x s =
      joint (bornProb (applyGateList (List.ofFn (common U w r)).flatten (ketZero (Site L))))
        (retainedWindow T w (r,j)) (r,j) x s := by
  let C := insert (r,last r) (retainedWindow univ w (r,last r))
  have ho : SupportedOn C (Strip.event (retainedWindow T w (r,j)) (r,j) x s) := by
    intro e W ψ h₁ h₂
    exact Strip.event_supported _ _ _ _ e W ψ
      (fun h => h₁ (window_subset T w r j h)) (fun h => h₂ (window_subset T w r j h))
  rw [common,physical_layers,born,← apply_layers,Strip.joint_eq_inner,Strip.joint_eq_inner,
    innerState_backwardCone_eq _ (layers_valid σ L d U) C _ ho,applyLayers_flatten]
  rfl

def size (r : Fin L) (w d : ℕ) := dim w d (r,last r)

def test (j : Fin L) (s : Bool) : ℕ → Sweep.Kernel (size r w d) ℂ :=
  Exact.matrix (common U w r) Exact.actual (retainedWindow T w (r,j)) w (r,j) x s

theorem test_joint (j : Fin L) (s : Bool) :
    (transfer (size r w d) L (test U T w r x j s)).1 =
      (joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) x s : ℂ) := by
  rw [joint_common U T w r x j s]
  exact Exact.matrix_joint (common U w r) _ (r,j) x s w
    (physical_matching U univ w (r,last r))
    (fun t g hg => (physical_support U univ w (r,last r) t g hg).1)
    (fun t g hg => (physical_support U univ w (r,last r) t g hg).2)

theorem test_same (i j k : Fin L) (a b : Bool) (hi : k ≠ i) (hj : k ≠ j)
    (h : k < i ↔ k < j) : test U T w r x i a k.val = test U T w r x j b k.val := by
  have hmem (y : Fin L) :
      (y,k) ∈ retainedWindow T w (r,i) ↔ (y,k) ∈ retainedWindow T w (r,j) := by
    simp only [retainedWindow,mem_inter,windowOf,mem_filter,past_iff,h]
  have ha (y : Fin L) (p : Qubit × Qubit) :
      TensorCost.accept (retainedWindow T w (r,i)) (r,i) x a (y,k) p ↔
      TensorCost.accept (retainedWindow T w (r,j)) (r,j) x b (y,k) p := by
    simp [TensorCost.accept,hmem,hi,hj]
  funext p q
  simp only [test,Exact.matrix,column,dif_pos k.isLt]
  refine congrArg (· * _) (prod_congr rfl fun y _ => ?_)
  simp only [Exact.boundary,TensorCost.wire,ha]
  rfl

def columns (k : ℕ) : Sweep.Column (size r w d) ℂ :=
  ⟨test U T w r x (last r) false k,
    test U T w r x (first r) false k,
    fun b => test U T w r x (if hk : k < L then ⟨k,hk⟩ else r) b k⟩

def scan : List (Bool → ℂ) × ℕ :=
  Sweep.run (Sweep.one _ _) (Sweep.pin _ _) ((List.range L).map (columns U T w r x))

theorem row_steps : (scan U T w r x).1.length = L ∧ (scan U T w r x).2 = 2*L := by
  simpa only [scan,List.length_map,List.length_range] using
    Sweep.count (Sweep.one _ _) (Sweep.pin _ _) ((List.range L).map (columns U T w r x))

theorem scan_joint (j : Fin L) :
    (scan U T w r x).1[j.val]? = some
      (fun s => (joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) x s : ℂ)) := by
  simp_rw [← test_joint U T w r x j]
  refine Sweep.occurrence j.isLt (columns U T w r x) (test U T w r x j) ?_ ?_ ?_
  · intro b k hk
    let q : Fin L := ⟨k,by omega⟩
    have hq : q < j := hk
    have ht : j ≤ last r := show j.val ≤ L - 1 by omega
    exact test_same U T w r x (last r) j q false b (hq.trans_le ht).ne hq.ne
      (iff_of_true (hq.trans_le ht) hq)
  · intro b
    simp only [columns,dif_pos j.isLt]
  · intro b k hk hL
    let q : Fin L := ⟨k,hL⟩
    have hq : j < q := hk
    have ht : first r ≤ j := Nat.zero_le _
    exact test_same U T w r x (first r) j q false b (ht.trans_lt hq).ne' hq.ne'
      (iff_of_false (not_lt.mpr (ht.trans_lt hq).le) (not_lt.mpr hq.le))

def normalize (p : Bool → ℂ) (b : Bool) : ℝ :=
  let q := (p false).re + (p true).re
  if q = 0 then 1/2 else (if b then (p true).re else (p false).re) / q

theorem scan_cond (j : Fin L) :
    ((scan U T w r x).1[j.val]?).map normalize =
      some (condBitOn (born σ L d U) (retainedWindow T w (r,j)) (r,j) x) := by
  rw [scan_joint]
  simp only [Option.map]
  congr 1
  funext b
  rw [← exactTransition_eq U T w (r,j) x b]
  simp only [normalize,exactTransition, fun s => (exactEvent_spec U T w (r,j) x s).1]

theorem size_bound : size r w d ≤ 4^((d+1)*(w+2*d+1)) :=
  dim_bound w d (r,last r)

end
end Paper.ReviewIterate.Row
