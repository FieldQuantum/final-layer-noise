import Paper.DepthCountPacking
import Paper.DepthCountSeam

/-!
# Reduction of the folded integral to integer squaring

The two progressions -n, -n+2, ... and -n+1, -n+3, ... contain the
allowed and forbidden columns at step n. The first one supplies the
extra departures in the reversal correction.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Pack
open Kernel Fold Finset

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, ih,sum_range_succ]

def line (n p i : ℕ) : ℤ := (p:ℤ)+2*i-n

def side (n p : ℕ) : Finset ℤ := (rows n).filter fun s => ((n:ℤ)+s)%2 = p

theorem line_sum (f : ℤ → ℚ) (n p : ℕ) (hp : p ≤ 1) :
    (∑ i ∈ range (n+1-p), f (line n p i)) = ∑ s ∈ side n p, f s := by
  apply Finset.sum_bij' (fun i _ => line n p i) (fun s _ => ((n:ℤ)+s).toNat/2)
  · intro i hi
    rw [mem_range] at hi
    rw [side,mem_filter,mem_rows,line]
    omega
  · intro s hs
    rw [side,mem_filter,mem_rows] at hs
    rw [mem_range]
    omega
  · intro i hi
    unfold line
    omega
  · intro s hs
    rw [side,mem_filter,mem_rows] at hs
    unfold line
    omega
  · intro i hi
    rfl

def factor (a b n p : ℕ) : ℕ := if (n+p)%2 = 0 then a else b

theorem factor_eq (a b : ℕ) {n p : ℕ} {s : ℤ} (hs : s ∈ side n p) :
    wgt a b s = ↑(factor a b n p) := by
  rw [side,mem_filter] at hs
  unfold wgt factor oddRow
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem squares_eq (L a b n p : ℕ) (hn : n ≤ L) (hp : p ≤ 1) :
    (factor a b n p:ℚ) * squares a b n p =
      Z^(2*offset n) * ∑ s ∈ rows L, if ((n:ℤ)+s)%2 = p then
        wgt a b s * rowQ a b Z n s * rowQ a b Z n s else 0 := by
  have hz : (∑ s ∈ side n p, wgt a b s * rowQ a b Z n s * rowQ a b Z n s) =
      ∑ s ∈ rows L, if ((n:ℤ)+s)%2 = p then wgt a b s * rowQ a b Z n s * rowQ a b Z n s
        else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_subset
    · intro s hs
      rw [side,mem_filter,mem_rows] at hs
      rw [mem_filter,mem_rows]
      exact ⟨hs.1.trans hn,hs.2⟩
    · intro s hs ht
      rw [mem_filter] at hs
      have hu : n < s.natAbs := by
        rw [side,mem_filter,mem_rows] at ht
        omega
      rw [rowQ,R_out _ _ _ _ hu,mul_zero]
  rw [← hz,squares,accum_eq,Nat.cast_sum]
  change (factor a b n p:ℚ) * (∑ i ∈ range (n+1-p), (square a b n (line n p i):ℚ)) = _
  rw [line_sum (fun s => (square a b n s : ℚ)) n p hp,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [square,Nat.cast_mul,row_rat,factor_eq a b hs, two_mul,pow_add]
  unfold rowQ
  ring

theorem aligned_eq (L a b n : ℕ) (hn : n ≤ L) :
    (aligned a b n : ℚ) = Z^(2*offset n) * allowed L a b Z n := by
  have he := squares_eq L a b n 0 hn (by decide)
  rw [aligned,Nat.cast_mul]
  simpa [factor,allowed,horizontal,Mode.normal] using he

theorem total_eq (L a b n : ℕ) (hn : n ≤ L) :
    (total a b n : ℚ) = Z^(2*offset n) * dot L a b Z n n := by
  have h₀ := squares_eq L a b n 0 hn (by decide)
  have h₁ := squares_eq L a b n 1 hn (by decide)
  have hf : (if n%2 = 0 then b else a) = factor a b n 1 := by
    unfold factor
    split_ifs <;> first | rfl | omega
  rw [total,aligned,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hf]
  change (factor a b n 0:ℚ)*_ + _ = _
  rw [h₀,h₁,← mul_add, ← Finset.sum_add_distrib,dot]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [Nat.cast_zero,Nat.cast_one]
  split_ifs <;> first | omega | ring

theorem reversal_eq (L a b n : ℕ) (hl : 2*n ≤ L) :
    (Kernel.reversal a b n : ℚ) = Z^(2*offset n) * error L a b Z n := by
  induction n with
  | zero => simp [Kernel.reversal,error_zero]
  | succ n ih =>
    cases n with
    | zero =>
      rw [Kernel.reversal,error_one L a b Z_ne (by omega)]
      norm_num [offset]
    | succ n =>
      have hu : 2*offset (n+1) ≤ 2*offset (n+2) :=
        Nat.mul_le_mul_left 2 (offset_mono (Nat.le_succ _))
      have ht : Z^(2*offset (n+1)) * Z^(2*offset (n+2)-2*offset (n+1)) =
          Z^(2*offset (n+2)) := by
        rw [← pow_add,Nat.add_sub_of_le hu]
      rw [Kernel.reversal,left_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
        aligned_eq L a b (n+1) (by omega),ih (by omega),
        error_step L a b Z_ne (n+1) (by omega) (by omega),← ht]
      push_cast
      ring

/-- Ordinary arcs returning to y=0 need only half of the crude area
offset for unrestricted walks. -/
theorem twice_area_le (w : Path) :
    2 * (area w).natAbs ≤ h w * (v w + (y w).natAbs) := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have hy := y_le w
    cases d with
    | east =>
      rw [area,h,v,y,Nat.add_mul,one_mul]
      omega
    | west =>
      rw [area,h,v,y,Nat.add_mul,one_mul]
      omega
    | north =>
      rw [area,h,v,y]
      exact ih.trans (Nat.mul_le_mul_left _ (by omega))
    | south =>
      rw [area,h,v,y]
      exact ih.trans (Nat.mul_le_mul_left _ (by omega))

theorem half_offset {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P (2*n))
    (hy : y w = 0) : (area w).natAbs ≤ 2*offset n := by
  have ha := twice_area_le w
  rw [hy,Int.natAbs_zero,add_zero] at ha
  have he := (hv w).trans (length_path hw)
  have hb : h w * v w ≤ n*n := by
    nlinarith [sq_nonneg ((h w:ℤ) - n)]
  have hm : n*n%4 ≤ 1 := by
    rw [Nat.mul_mod]
    have hx : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases hx with hh|hh|hh|hh <;> rw [hh] <;> decide
  unfold offset
  omega

def integral (a b off : ℕ) (S : Finset Path) : ℕ :=
  ∑ w ∈ S, mono a b w * B^((off:ℤ)+area w).toNat

theorem integral_rat {S : Finset Path} {off : ℕ}
    (hs : ∀ w ∈ S, (area w).natAbs ≤ off) (a b : ℕ) :
    (integral a b off S : ℚ) = Z^off * ∑ w ∈ S, amp a b Z w := by
  rw [integral,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have ha := hs w hw
  rw [Nat.cast_mul,Nat.cast_pow]
  change (mono a b w : ℚ) * Z^((off:ℤ)+area w).toNat = _
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_add₀ Z_ne,zpow_natCast,amp]
  ring

def axis (P : Mode) (m : ℕ) := (paths P m).toFinset.filter fun w => y w = 0

theorem axis_rat (P : Mode) (a b m : ℕ) :
    ∑ w ∈ axis P m, amp a b Z w = R P a b Z m 0 := by
  rw [axis,Finset.sum_filter,List.sum_toFinset _ (paths_nodup P m)]
  rfl

theorem loop_integral (a b n : ℕ) (ha : 0 < a) :
    loop a b n = integral a b (2*offset n) (axis horizontal (2*n)) := by
  have hs : ∀ w ∈ axis horizontal (2*n), (area w).natAbs ≤ 2*offset n := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    exact half_offset (List.mem_toFinset.mp h₁) h₂
  have ht : total a b n = Kernel.reversal a b n +
      integral a b (2*offset n) (axis horizontal (2*n)) * a := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_add,Nat.cast_mul,integral_rat hs,axis_rat,total_eq (2*n) _ _ _ (by omega),
      reversal_eq (2*n) _ _ _ le_rfl,error,rowQ]
    ring
  rw [loop,ht,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ ha]

end Paper.DepthCount.Walk.Pack
