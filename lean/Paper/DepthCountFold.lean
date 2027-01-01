import Paper.DepthCountRows
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Folding a closed walk at its midpoint

Write the row transfer as a diagonal plus a tridiagonal matrix. The two
successive parities have adjoint matrices for the row weights a,b. The
resulting telescoping identity expresses the return polynomial at time
2 n using squares of rows at time n and one reversal correction.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Fold

open Finset Kernel

def rows (L : ℕ) : Finset ℤ := Icc (-(L : ℤ)) L

def wgt (a b : ℕ) (s : ℤ) : ℚ := if oddRow s then b else a

def adj (s t : ℤ) : Prop := t = s-1 ∨ t = s+1

instance (s t : ℤ) : Decidable (adj s t) := by unfold adj; infer_instance

def mat (a b : ℕ) (z : ℚ) (m : ℕ) (s t : ℤ) : ℚ :=
  (if s = t then diag horizontal a b z s else 0) +
    (if adj s t then neighbor horizontal a b m s else 0)

def rowQ (a b : ℕ) (z : ℚ) (n : ℕ) := R horizontal a b z n

def corr (a b : ℕ) (z : ℚ) (j : ℕ) (s : ℤ) : ℚ :=
  if j = 0 then 0 else prev horizontal a b (j+1) s * rowQ a b z (j-1) s

def dot (L a b : ℕ) (z : ℚ) (j k : ℕ) : ℚ :=
  ∑ s ∈ rows L, wgt a b s * rowQ a b z j s * rowQ a b z k s

def lag (L a b : ℕ) (z : ℚ) (m j k : ℕ) : ℚ :=
  ∑ s ∈ rows L, wgt a b s * prev horizontal a b m s * rowQ a b z j s * rowQ a b z k s

theorem mem_rows {s : ℤ} {L : ℕ} : s ∈ rows L ↔ s.natAbs ≤ L := by
  rw [rows,mem_Icc]
  omega

theorem adjoint (a b : ℕ) (z : ℚ) {m n : ℕ} (hp : (m+n)%2 = 1) (s t : ℤ) :
    wgt a b s * mat a b z m s t = wgt a b t * mat a b z n t s := by
  unfold mat
  by_cases h : s = t
  · subst t
    simp [adj,show s ≠ s-1 by omega]
  have he : adj s t ↔ adj t s := by unfold adj; omega
  by_cases ht : adj s t
  · have hv : horizontal.normal m s = horizontal.normal n t := by
      unfold adj at ht
      simp [horizontal, Mode.normal, show ((m : ℤ) + s) % 2 = ((n : ℤ) + t) % 2 by omega]
    have hm (u : ℤ) : wgt a b u * (vertical a b u : ℚ) = (a:ℚ)*b := by
      unfold wgt vertical
      split <;> simp [mul_comm]
    simp only [if_neg h,if_neg (Ne.symm h), if_pos ht,if_pos (he.mp ht),zero_add,neighbor,hv]
    split <;> simp [hm]
  · simp [h,(Ne.symm h),ht,mt he.mpr ht]

private theorem eval_at (L : ℕ) (f : ℤ → ℚ) (hf : ∀ t ∉ rows L, f t = 0)
    (u : ℤ) (c : ℚ) :
    (∑ t ∈ rows L, (if t = u then c else 0) * f t) = c * f u := by
  by_cases hu : u ∈ rows L
  · simp [ite_mul, hu]
  · simp [ite_mul, hu,hf u hu]

theorem transfer (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) {j : ℕ} (hj : j ≤ L) (s : ℤ) :
    (∑ t ∈ rows L, mat a b z (j+1) s t * rowQ a b z j t) =
      rowQ a b z (j+1) s + corr a b z j s := by
  have hf (u : ℤ) (hu : u ∉ rows L) : rowQ a b z j u = 0 :=
    R_out _ _ _ _ (lt_of_le_of_lt hj (lt_of_not_ge (mt mem_rows.mpr hu)))
  have hm (t : ℤ) : mat a b z (j+1) s t = (if t = s then diag horizontal a b z s else 0) +
      ((if t = s-1 then neighbor horizontal a b (j+1) s else 0) +
       (if t = s+1 then neighbor horizontal a b (j+1) s else 0)) := by
    unfold mat adj
    split_ifs <;> first | omega | ring
  simp_rw [hm,add_mul,sum_add_distrib,eval_at L _ hf, ← mul_add]
  unfold rowQ corr
  cases j with
  | zero => simpa using (R_one horizontal a b hz s).symm
  | succ j => simpa [rowQ] using (R_step horizontal a b hz j s).symm

theorem swap (L a b : ℕ) {z : ℚ} (hz : z ≠ 0)
    {j k : ℕ} (hj : j ≤ L) (hk : k ≤ L) (hp : (j+k)%2 = 1) :
    (∑ s ∈ rows L, wgt a b s * (rowQ a b z (j+1) s + corr a b z j s) * rowQ a b z k s) =
    ∑ s ∈ rows L, wgt a b s * rowQ a b z j s * (rowQ a b z (k+1) s + corr a b z k s) := by
  simp_rw [← transfer L a b hz hj, ← transfer L a b hz hk, Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_assoc (wgt a b t),adjoint a b z (m := j+1) (n := k+1) (by omega)]
  ring

end Paper.DepthCount.Walk.Fold
