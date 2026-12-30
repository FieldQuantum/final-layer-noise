import Paper.TensorChainCore

/-!
# SM S10. Reusing left and right environments within a row

The unit of work here is a column visit. A reverse visit builds the
unobserved suffix. A forward visit computes the two joint masses and
passes on the prefix appropriate to the chosen outcome. Each visit can
include several scalar or matrix operations. Suffix vectors and the
running prefix are explicitly materialized.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Sweep

open Finset Paper.Contraction Paper.TensorChain
variable {R : Type} [CommSemiring R] {D : ℕ}

abbrev Kernel (D : ℕ) (R : Type) := Fin D → Fin D → R
abbrev Env (D : ℕ) (R : Type) := Vector R D

structure Column (D : ℕ) (R : Type) where
  observed : Kernel D R
  free : Kernel D R
  test : Bool → Kernel D R

def step (v : Env D R) (K : Kernel D R) : Env D R :=
  Vector.ofFn fun j => ∑ i : Fin D, v[i.val] * K i j

def back (K : Kernel D R) (u : Env D R) : Env D R :=
  Vector.ofFn fun i => ∑ j : Fin D, K i j * u[j.val]

def pair (v u : Env D R) : R := ∑ i : Fin D, v[i.val] * u[i.val]

theorem adjoint (v u : Env D R) (K : Kernel D R) :
    pair v (back K u) = pair (step v K) u := by
  simp only [pair,back,step,Vector.getElem_ofFn,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- Suffix at the entrance, all suffixes immediately after the
corresponding column, and reverse visit count. -/
def prepare (u : Env D R) :
    List (Column D R) → Env D R × List (Column D R × Env D R) × ℕ
  | [] => (u,[],0)
  | c :: cs =>
    let tail := prepare u cs
    (back c.free tail.1,(c,tail.1) :: tail.2.1,tail.2.2+1)

/-- With both possible masses evaluated at this column, propagate the
selected record to the next column and count this forward visit. -/
def visit (v : Env D R) : List (Column D R × Env D R) → List (Bool → R) × ℕ
  | [] => ([],0)
  | (c,r) :: cs =>
    let out := fun b => pair (step v (c.test b)) r
    let tail := visit (step v c.observed) cs
    (out :: tail.1,tail.2+1)

def run (v u : Env D R) (cs : List (Column D R)) : List (Bool → R) × ℕ :=
  let rev := prepare u cs
  let fwd := visit v rev.2.1
  (fwd.1,rev.2.2+fwd.2)

theorem prepare_count (u : Env D R) (cs : List (Column D R)) :
    (prepare u cs).2.1.length = cs.length ∧ (prepare u cs).2.2 = cs.length := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih => simp [prepare,ih.1,ih.2]

theorem visit_count (v : Env D R) (cs : List (Column D R × Env D R)) :
    (visit v cs).1.length = cs.length ∧ (visit v cs).2 = cs.length := by
  induction cs generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih => simp [visit,(ih _).1,(ih _).2]

theorem count (v u : Env D R) (cs : List (Column D R)) :
    (run v u cs).1.length = cs.length ∧ (run v u cs).2 = 2*cs.length := by
  simp only [run,(visit_count _ _).1,(visit_count _ _).2,
    (prepare_count _ _).1,(prepare_count _ _).2,two_mul,and_self]

theorem suffix (v u : Env D R) (cs : List (Column D R)) :
    pair v (prepare u cs).1 = pair ((cs.map Column.free).foldl step v) u := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [prepare,List.map_cons,List.foldl_cons,adjoint,ih]

theorem split (v u : Env D R) (left right : List (Column D R)) (c : Column D R) :
    (run v u (left ++ c :: right)).1[left.length]? = some (fun b =>
      pair (((left.map Column.observed) ++ c.test b :: right.map Column.free).foldl step v) u) := by
  induction left generalizing v with
  | nil =>
    simp only [run,List.nil_append,prepare,visit,List.length_nil,List.getElem?_cons_zero,
      List.map_nil,List.foldl_cons,suffix]
  | cons k ks ih =>
    simpa only [run,List.cons_append,prepare,visit,List.length_cons,List.getElem?_cons_succ,
      List.map_cons,List.foldl_cons] using ih (step v k.observed)

def one (D : ℕ) (R : Type) [CommSemiring R] : Env D R := Vector.ofFn fun _ => 1

def pin (D : ℕ) (R : Type) [CommSemiring R] : Env D R :=
  Vector.ofFn fun i : Fin D => if i.val = 0 then 1 else 0

theorem prefix_eq (M : ℕ → Kernel D R) (L : ℕ) :
    ((List.range L).map M).foldl step (one D R) =
      (forward (D := fun _ => D) (fun _ => 1) M L).1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil, ih,forward,step,Vector.getElem_ofFn,dot_spec]

theorem transfer_eq (M : ℕ → Kernel D R) (L : ℕ) :
    pair (((List.range L).map M).foldl step (one D R)) (pin D R) = (transfer D L M).1 := by
  rw [prefix_eq]
  simp only [pair,pin,Vector.getElem_ofFn,transfer,contract,dot_spec]

theorem occurrence {L j : ℕ} (hj : j < L) (K : ℕ → Column D R)
    (M : Bool → ℕ → Kernel D R)
    (hpre : ∀ b k, k < j → (K k).observed = M b k)
    (hcur : ∀ b, (K j).test b = M b j)
    (hpost : ∀ b k, j < k → k < L → (K k).free = M b k) :
    (run (one D R) (pin D R) ((List.range L).map K)).1[j]? =
      some (fun b => (transfer D L (M b)).1) := by
  let tail := List.range' (j+1) (L-(j+1))
  have he : List.range L = List.range j ++ j :: tail := by
    have h := List.range'_append_1 (s := 0) (m := j) (n := L-(j+1)+1)
    rw [show j + (L - (j + 1) + 1) = L by omega,Nat.zero_add,List.range'_succ] at h
    simpa only [List.range_eq_range',tail] using h.symm
  have hlen : ((List.range j).map K).length = j := by simp
  have hs := split (one D R) (pin D R) ((List.range j).map K) (tail.map K) (K j)
  rw [hlen] at hs
  rw [he,List.map_append,List.map_cons,hs]
  congr 1
  funext b
  rw [← transfer_eq,he,List.map_append,List.map_cons,hcur]
  have hleft : ((List.range j).map K).map Column.observed = (List.range j).map (M b) := by
    rw [List.map_map]
    exact List.map_congr_left fun k hk => hpre b k (List.mem_range.mp hk)
  have hright : (tail.map K).map Column.free = tail.map (M b) := by
    rw [List.map_map]
    refine List.map_congr_left fun k hk => hpost b k ?_ ?_
    all_goals
      have ht := List.mem_range'.mp hk
      omega
  rw [hleft,hright]

end Paper.ReviewIterate.Sweep
