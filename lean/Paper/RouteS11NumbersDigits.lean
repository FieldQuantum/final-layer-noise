import Paper.DepthCountRotation
import Paper.ContourWalkArea
import Paper.RouteS11NumbersLog
import Mathlib.Data.Nat.Digits

/-!
# Reading the packed area counts in the S11 finite check

The script removes the negative-area digits, then reads 120-bit words
until the remaining integer vanishes. Prove the two asserted list-length
bounds, and identify the actual list slices with the strict area cutoffs.
-/

set_option autoImplicit false

namespace Paper.DepthCount.Walk.Digits
open Finset Kernel

def positiveParts (m z : ℕ) : List ℕ :=
  Nat.digits radix (z >>> (120 * offset m))

theorem words_step (z : ℕ) :
    Nat.digits radix z =
      if z = 0 then [] else (z &&& (2^120 - 1)) :: Nat.digits radix (z >>> 120) := by
  split
  · next hz => rw [hz,Nat.digits_zero]
  · next hz =>
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < radix) hz,
      Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    rfl

private theorem word_at (a z : ℕ) :
    ((Nat.digits radix z)[a]?).getD 0 = (z >>> (120*a)) % radix := by
  induction a generalizing z with
  | zero =>
    by_cases hz : z = 0
    · simp [hz]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < radix) hz]
    simp
  | succ a ih =>
    by_cases hz : z = 0
    · simp [hz]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < radix) hz,
      List.getElem?_cons_succ,ih,show 120*(a+1) = 120+120*a by omega,
      Nat.shiftRight_add,Nat.shiftRight_eq_div_pow z 120]
    rfl

theorem positiveParts_digit (m z a : ℕ) :
    ((positiveParts m z)[a]?).getD 0 = digit m a z := by
  rw [positiveParts,word_at,digit,Nat.mul_add,Nat.shiftRight_add]

private theorem length_of_zero {m z k : ℕ}
    (h : ∀ a, k < a → digit m a z = 0) : (positiveParts m z).length ≤ k+1 := by
  apply le_of_not_gt
  intro hg
  have hne : positiveParts m z ≠ [] := by
    intro he
    rw [he,List.length_nil] at hg
    omega
  have hn := Nat.getLast_digit_ne_zero radix (Nat.digits_ne_nil_iff_ne_zero.mp hne)
  change (positiveParts m z).getLast hne ≠ 0 at hn
  have hd := h ((positiveParts m z).length-1) (by omega)
  rw [← positiveParts_digit,List.getElem?_eq_getElem (by omega),
    Option.getD_some,← List.getLast_eq_getElem hne] at hd
  exact hn hd

theorem loop_list_length {L A m : ℕ} (hl : m ≤ L) (hm : m ≤ 104) :
    (positiveParts m (visit horizontal L A m 0 0)).length ≤ m*m/16+1 := by
  apply length_of_zero
  intro a ha
  rw [loop_digit hl hm,card_eq_zero,eq_empty_iff_forall_not_mem]
  intro w hw
  obtain ⟨hw,hx,hy,he⟩ := mem_filter.mp hw
  have h := ContourWalk.loop_area hx hy
  rw [he,length_path (List.mem_toFinset.mp hw),sq,← Nat.cast_mul] at h
  omega

theorem arc_list_length (P : Mode) {L A m : ℕ} (ha : m ≤ A) (hm : m ≤ 104)
    (hp : 0 < m) :
    (positiveParts m (returns P L A m)).length ≤ m*m/8+1 := by
  apply length_of_zero
  intro a h
  rw [arc_digit P ha hm hp,card_eq_zero,eq_empty_iff_forall_not_mem]
  intro w hw
  obtain ⟨hw,hy,_,he⟩ := mem_filter.mp hw
  have hb := ContourWalk.arc_area hy
  rw [he,length_path (List.mem_toFinset.mp hw),sq,← Nat.cast_mul] at hb
  omega

private theorem drop_sum {n : ℕ} (l : List ℕ) (k : ℕ) (hl : l.length ≤ n) :
    (l.drop k).sum = ∑ a ∈ range n, if k ≤ a then (l[a]?).getD 0 else 0 := by
  induction n generalizing l k with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
  | succ n ih =>
    cases l with
    | nil => simp
    | cons z l =>
      have h : l.length ≤ n := Nat.le_of_succ_le_succ hl
      rw [sum_range_succ']
      cases k with
      | zero => simpa [add_comm] using congrArg (fun v => z+v) (ih l 0 h)
      | succ k => simpa using ih l k h

open Paper.DepthProof.Precision

def sliceCount (u : ℚ) (c m z : ℕ) :=
  ((positiveParts m z).drop (⌊((c:ℚ)/1000*m)/u⌋₊ + 1)).sum

variable {u : ℚ} {c m z : ℕ}

theorem slice_eq (hc : Scheduled c) (hm : m ≤ 104)
    (hu : u ∈ Set.Icc (logLo 2 (scriptShift 2)) (logHi 2 (scriptShift 2)))
    (hl : (positiveParts m z).length ≤ offset m + 1) :
    sliceCount u c m z = accepted c m z := by
  rw [sliceCount,script_cut hc hm hu,drop_sum _ _ hl,accepted,sum_filter]
  simp only [positiveParts_digit,Nat.succ_le_iff]

theorem loop_slice (hc : Scheduled c) (hm : m ≤ 104)
    (hu : u ∈ Set.Icc (logLo 2 (scriptShift 2)) (logHi 2 (scriptShift 2))) :
    sliceCount u c m (visit horizontal 104 56 m 0 0) = loopCount c m := by
  have h := loop_list_length (A := 56) hm hm
  rw [slice_eq hc hm hu (by unfold offset; omega),accepted_loops hm hm]

private theorem return_slice (P : Mode) (L : ℕ) (hc : Scheduled c)
    (hm : m ≤ 56) (hp : 0 < m)
    (hu : u ∈ Set.Icc (logLo 2 (scriptShift 2)) (logHi 2 (scriptShift 2))) :
    sliceCount u c m (returns P L 56 m) = accepted c m (returns P L 56 m) := by
  have h := arc_list_length P (L := L) hm (by omega) hp
  exact slice_eq hc (by omega) hu (by unfold offset; omega)

theorem arc_slices (hc : Scheduled c) (hm : m ≤ 56) (hp : 0 < m)
    (hu : u ∈ Set.Icc (logLo 2 (scriptShift 2)) (logHi 2 (scriptShift 2))) :
    max (max (sliceCount u c m (returns ⟨false,false⟩ 104 56 m))
      (sliceCount u c m (returns ⟨false,true⟩ 0 56 m)))
      (max (sliceCount u c m (returnsVertical false 104 56 m))
        (sliceCount u c m (returnsVertical true 0 56 m))) = maxArcCount c m := by
  rw [← script_arcs hm hp c]
  simp only [returnsVertical_eq _ hm,return_slice _ _ hc hm hp hu]

end Paper.DepthCount.Walk.Digits
