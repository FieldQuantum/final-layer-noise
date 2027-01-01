import Paper.DepthCountVisit
import Mathlib.Data.Int.Interval

/-!
# Axis returns in the supplementary integer algorithm

Subtracting the final tangent steps from the full sum over the axis
counts exactly the walks whose last step is normal to the axis.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Digits

open Finset Laurent

def sumAxis (P : Mode) (L A m : ℕ) :=
  ∑ s ∈ Icc (-(m:ℤ)) m, visit P L A m s 0

def tanAxis (P : Mode) (L A : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if P.tangential 0 then
      move (2*sumAxis P L A n - tanAxis P L A n) (delta (n+1) n)
    else 0

def returns (P : Mode) (L A m : ℕ) := sumAxis P L A m - tanAxis P L A m

theorem axis_eq (P : Mode) {L A m : ℕ} (hm : m ≤ A) :
    sumAxis P L A m = value m (Pack.axis P m) := by
  have hn (s : ℤ) : needed L A m s 0 := by
    simp only [needed,decide_eq_true_eq]
    right
    simpa using hm
  simp only [sumAxis,visit_eq P (hn _),packed,vertices,value,Pack.axis,sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w hw
  have hi : x w ∈ Icc (-(m:ℤ)) m := by
    have hx (u : Path) : (x u).natAbs ≤ h u := by
      induction u with
      | nil => decide
      | cons d u ih => cases d <;> simp only [x,h] <;> omega
    have := (hv w).trans (length_path (List.mem_toFinset.mp hw))
    have := hx w
    rw [mem_Icc]
    omega
  rw [sum_eq_single_of_mem _ hi]
  · simp
  · intro s _ h
    simp [Ne.symm h]

theorem cast_axis (P : Mode) (m n : ℕ) :
    (value m (Pack.axis P n) : ℚ) = axisSum P n (test m) := by
  rw [value,Pack.axis,Nat.cast_sum,sum_filter,List.sum_toFinset _ (paths_nodup P n)]
  rfl

theorem cast_tangent (P : Mode) (m n : ℕ) :
    (value m (Pack.tangentSet P n) : ℚ) = tangentSum P n (test m) := by
  rw [value,Pack.tangentSet,Pack.axis,Nat.cast_sum,sum_filter,sum_filter,
    List.sum_toFinset _ (paths_nodup P n)]
  unfold tangentSum mass
  congr 1
  apply List.map_congr_left
  intro w _
  unfold tangent onAxis test
  split_ifs <;> rfl

theorem move_next {P : Mode} {n : ℕ} {S : Finset Path} (hs : S ⊆ (paths P n).toFinset) :
    move (value n S) (delta (n+1) n) = value (n+1) S := by
  have hd (w : Path) (hw : w ∈ S) : 0 ≤ (Kernel.offset (n+1):ℤ) + (area w + 0) := by
    have := area_offset (List.mem_toFinset.mp (hs hw))
    have := Pack.offset_mono (by omega : n ≤ n+1)
    omega
  simpa [delta,value] using shift_value hs hd

private theorem move_linear (x y n : ℕ) :
    move (2*x-y) (delta (n+1) n) =
      2*move x (delta (n+1) n) - move y (delta (n+1) n) := by
  have hd : 0 ≤ delta (n+1) n := by
    have := Pack.offset_mono (by omega : n ≤ n+1)
    unfold delta
    omega
  simp only [move,if_pos hd,Nat.shiftLeft_eq,Nat.sub_mul,mul_assoc]

theorem tangent_eq (P : Mode) {L A m : ℕ} (hm : m ≤ A) :
    tanAxis P L A m = value m (Pack.tangentSet P m) := by
  induction m with
  | zero =>
    rw [tanAxis]
    apply Nat.cast_injective (R := ℚ)
    rw [cast_tangent,tangent_zero,Nat.cast_zero]
  | succ n ih =>
    have hn : n ≤ A := by omega
    rw [tanAxis,axis_eq P hn,ih hn]
    split
    next ht =>
      have hs : Pack.axis P n ⊆ (paths P n).toFinset := filter_subset _ _
      have hst : Pack.tangentSet P n ⊆ (paths P n).toFinset := (filter_subset _ _).trans hs
      rw [move_linear,move_next hs,move_next hst]
      have he : value (n+1) (Pack.tangentSet P (n+1)) + value (n+1) (Pack.tangentSet P n) =
          2 * value (n+1) (Pack.axis P n) := by
        apply Nat.cast_injective (R := ℚ)
        rw [Nat.cast_add,cast_tangent,cast_tangent,Nat.cast_mul,Nat.cast_ofNat,
          cast_axis,tangent_step,if_pos ht,sub_add_cancel]
      rw [← he,Nat.add_sub_cancel]
    next ht =>
      apply Nat.cast_injective (R := ℚ)
      rw [cast_tangent,tangent_forbidden (Bool.not_eq_true _ |>.mp ht),Nat.cast_zero]

theorem returns_eq (P : Mode) {L A m : ℕ} (hm : m ≤ A) (h₀ : 0 < m) :
    returns P L A m = value m (Pack.normalSet P m) := by
  have he : value m (Pack.axis P m) =
      value m (Pack.normalSet P m) + value m (Pack.tangentSet P m) := by
    unfold value Pack.normalSet Pack.tangentSet
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    cases w with
    | nil =>
      have := length_path (List.mem_toFinset.mp (mem_filter.mp hw).1)
      simp at this
      omega
    | cons d w => cases d <;> simp [Pack.tangentLast,normalLast]
  rw [returns,axis_eq P hm,tangent_eq P hm,he,Nat.add_sub_cancel]

theorem arc_digit (P : Mode) {L A m : ℕ} (ha : m ≤ A) (hm : m ≤ 104) (h₀ : 0 < m)
    (a : ℕ) :
    digit m a (returns P L A m) =
      ((paths P m).toFinset.filter fun w =>
        y w = 0 ∧ normalLast w = true ∧ area w = a).card := by
  have hs : Pack.axis P m ⊆ (paths P m).toFinset := filter_subset _ _
  have hst : Pack.normalSet P m ⊆ (paths P m).toFinset := (filter_subset _ _).trans hs
  rw [returns_eq P ha h₀,digit_value hm hst]
  simp [Pack.normalSet,Pack.axis,filter_filter,and_assoc]

/-- Sum precisely the digits surviving the strict area test. -/
def accepted (c m z : ℕ) : ℕ :=
  ∑ a ∈ (range (Kernel.offset m+1)).filter (Kernel.cut c m < ·), digit m a z

theorem accepted_eq {P : Mode} {m : ℕ} {S : Finset Path} (hm : m ≤ 104)
    (hs : S ⊆ (paths P m).toFinset) (c : ℕ) :
    accepted c m (value m S) = (S.filter fun w => (Kernel.cut c m:ℤ) < area w).card := by
  simp only [accepted,digit_value hm hs]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w hw
  have ho := area_offset (List.mem_toFinset.mp (hs hw))
  by_cases h : (Kernel.cut c m:ℤ) < area w
  · rw [if_pos h,sum_eq_single_of_mem (area w).toNat]
    · rw [if_pos (by omega)]
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    · intro a _ ha
      exact if_neg (by omega)
  · rw [if_neg h]
    apply sum_eq_zero
    intro a ha
    have := (mem_filter.mp ha).2
    exact if_neg (by omega)

theorem accepted_loops {L A m : ℕ} (hl : m ≤ L) (hm : m ≤ 104) (c : ℕ) :
    accepted c m (visit Kernel.horizontal L A m 0 0) = loopCount c m := by
  have hn : needed L A m 0 0 := by simpa [needed] using (Or.inl hl : m ≤ L ∨ m ≤ A)
  have hs : vertices Kernel.horizontal m 0 0 ⊆ (paths Kernel.horizontal m).toFinset :=
    filter_subset _ _
  rw [visit_eq _ hn,packed,accepted_eq hm hs]
  simp [vertices,loopCount,loopSet,filter_filter,and_assoc]

theorem accepted_arcs (P : Mode) {L A m : ℕ} (ha : m ≤ A) (hm : m ≤ 104) (h₀ : 0 < m)
    (c : ℕ) : accepted c m (returns P L A m) = arcCount P c m := by
  have hs : Pack.axis P m ⊆ (paths P m).toFinset := filter_subset _ _
  have hst : Pack.normalSet P m ⊆ (paths P m).toFinset := (filter_subset _ _).trans hs
  rw [returns_eq P ha h₀,accepted_eq hm hst]
  simp [Pack.normalSet,Pack.axis,arcCount,arcSet,filter_filter,and_assoc]

end Paper.DepthCount.Walk.Digits
