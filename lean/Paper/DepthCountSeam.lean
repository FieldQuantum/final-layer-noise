import Paper.DepthCountFold

/-!
# The correction at the midpoint of a folded walk

The separately summed rows of the previous matching account for the
extra two possible departures from an allowed column. The initial
correction is four since the empty prefix forbids no departure.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Fold

open Kernel Finset

def allowed (L a b : ℕ) (z : ℚ) (j : ℕ) : ℚ :=
  ∑ s ∈ rows L, if horizontal.normal j s then
    wgt a b s * rowQ a b z j s * rowQ a b z j s else 0

def delta (L a b : ℕ) (z : ℚ) (j k : ℕ) : ℚ :=
  dot L a b z (j+1) (k+1) - lag L a b z (j+2) j k

def error (L a b : ℕ) (z : ℚ) (n : ℕ) : ℚ :=
  dot L a b z n n - a * rowQ a b z (2*n) 0

theorem shift_lag (a b : ℕ) {j k : ℕ} (hp : j%2 = k%2) (hj : 2 < j) (hk : 2 < k)
    (s : ℤ) : prev horizontal a b j s = prev horizontal a b k s := by
  have h : horizontal.normal j s = horizontal.normal k s := by
    simp [horizontal,Mode.normal,show ((j:ℤ)+s)%2 = ((k:ℤ)+s)%2 by omega]
  simp [prev,Kernel.choices,Mode.degree,h,hj,hk]

theorem swap_step (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) {j k : ℕ}
    (hj : j+1 ≤ L) (hk : k+1 ≤ L) (hp : (j+k)%2 = 1) :
    dot L a b z (j+2) (k+1) + lag L a b z (j+2) j (k+1) =
      dot L a b z (j+1) (k+2) + lag L a b z (k+2) (j+1) k := by
  have hs := swap L a b hz hj hk (by omega)
  simp only [corr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, mul_add,add_mul,
    sum_add_distrib] at hs
  unfold dot lag
  convert hs using 2
  all_goals
    apply sum_congr rfl
    intro s _
    ring

theorem delta_slide (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) {j k : ℕ}
    (hj : j+1 ≤ L) (hk : k+1 ≤ L) (hp : (j+k)%2 = 1) (hk₀ : 0 < k) :
    delta L a b z (j+1) k = delta L a b z j (k+1) := by
  have he : lag L a b z (j+3) (j+1) k = lag L a b z (k+2) (j+1) k := by
    unfold lag
    apply sum_congr rfl
    intro s _
    rw [shift_lag a b (j := j+3) (k := k+2) (by omega) (by omega) (by omega)]
  unfold delta
  rw [he]
  linarith only [swap_step L a b hz hj hk hp]

theorem delta_iter (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) {j k : ℕ}
    (hl : j+k+1 ≤ L) (hj : j ≤ k) (hp : (j+k)%2 = 0) :
    delta L a b z j k = delta L a b z 0 (j+k) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [delta_slide L a b hz (j := j) (k := k) (by omega) (by omega) (by omega) (by omega)]
    rw [ih (k := k+1) (by omega) (by omega) (by omega)]
    congr 1
    omega

theorem dot_zero (L a b : ℕ) (z : ℚ) (k : ℕ) :
    dot L a b z 0 k = (a:ℚ) * rowQ a b z k 0 := by
  unfold dot
  rw [Finset.sum_eq_single_of_mem 0 (by simp [mem_rows])]
  · simp [rowQ,R_zero,wgt,oddRow]
  · intro s _ hs
    simp [rowQ,R_zero,hs]

theorem lag_zero (L a b : ℕ) (z : ℚ) (m k : ℕ) :
    lag L a b z m 0 k = (a:ℚ) * prev horizontal a b m 0 * rowQ a b z k 0 := by
  unfold lag
  rw [Finset.sum_eq_single_of_mem 0 (by simp [mem_rows])]
  · simp [rowQ,R_zero,wgt,oddRow]
  · intro s _ hs
    simp [rowQ,R_zero,hs]

private theorem seed (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) (n : ℕ) (hl : 2*n+1 ≤ L) :
    dot L a b z 1 (2*n+1) =
      dot L a b z 0 (2*n+2) + lag L a b z (2*n+2) 0 (2*n) := by
  have hs := swap L a b hz (Nat.zero_le L) hl (by omega)
  simp only [corr, if_true, add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
    mul_add,sum_add_distrib] at hs
  unfold dot lag
  convert hs using 2
  apply sum_congr rfl
  intro s _
  ring

private theorem prev_two (a b : ℕ) : prev horizontal a b 2 0 = 4*(a:ℚ)*b := by
  norm_num [prev,Kernel.choices,horizontal,Mode.degree,Mode.tangential,Mode.normal,Bool.toNat]
  ring

private theorem prev_succ (a b n : ℕ) (hn : 0 < n) (s : ℤ) :
    prev horizontal a b (n+2) s =
      if horizontal.normal n s then 3*(a:ℚ)*b else (a:ℚ)*b := by
  have h : horizontal.normal (n+2) s = horizontal.normal n s := by
    unfold Mode.normal
    rw [show ((↑(n+2) : ℤ) + s) % 2 = (n+s) % 2 by omega]
  unfold prev Kernel.choices Mode.degree
  rw [h, if_pos (show 2 < n+2 by omega)]
  have t : horizontal.tangential s = true := rfl
  rw [t]
  cases horizontal.normal n s <;> norm_num [Bool.toNat]
  ring

private theorem lag_succ (L a b : ℕ) (z : ℚ) (n : ℕ) (hn : 0 < n) :
    lag L a b z (n+2) n n =
      (a:ℚ)*b * (dot L a b z n n + 2*allowed L a b z n) := by
  unfold lag dot allowed
  rw [Finset.mul_sum, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [prev_succ a b n hn]
  split <;> ring

theorem error_zero (L a b : ℕ) (z : ℚ) : error L a b z 0 = 0 := by
  rw [error, dot_zero, Nat.mul_zero,sub_self]

theorem error_one (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) (hl : 1 ≤ L) :
    error L a b z 1 = 4 * (a:ℚ) * a * b := by
  have hs := seed L a b hz 0 (by omega)
  norm_num only [Nat.mul_zero,zero_add,dot_zero,lag_zero,prev_two] at hs
  have he : rowQ a b z 0 0 = 1 := by simp [rowQ,R_zero]
  rw [error, hs, Nat.mul_one,he]
  ring

theorem error_step (L a b : ℕ) {z : ℚ} (hz : z ≠ 0) (n : ℕ)
    (hn : 0 < n) (hl : 2*n+1 ≤ L) :
    error L a b z (n+1) = (a:ℚ)*b*(2*allowed L a b z n + error L a b z n) := by
  have hx := delta_iter L a b hz (j := n) (k := n) (by omega) le_rfl (by omega)
  rw [← two_mul,delta,delta,seed L a b hz n hl,dot_zero,lag_zero,lag_zero,
    prev_two,prev_succ a b (2*n) (by omega),lag_succ L a b z n hn] at hx
  have he : horizontal.normal (2*n) 0 = true := by
    simp [horizontal,Mode.normal,Bool.toNat]
  rw [if_pos he] at hx
  unfold error
  rw [Nat.mul_add, Nat.mul_one]
  linarith only [hx]

end Paper.DepthCount.Walk.Fold
