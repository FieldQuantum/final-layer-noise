import Paper.DepthCountMonotone
import Paper.DepthCountVertex
import Paper.DepthCountGrowth

/-!
# The 120-bit area counters in the supplementary audit

This checks the alternate packing used in the supplementary script.
The sum of *all* walk multiplicities is less than the radix, even at
length 104. The shifted area index is valid before and after each move.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Digits

open Dir Finset Kernel

def radix : ℕ := 2^120

theorem radix_pos : 0 < radix := by decide

theorem all_walks (P : Mode) (m : ℕ) :
    ((paths P m).toFinset.card:ℝ) ≤ 4*(214/100:ℝ)^m := by
  cases m with
  | zero => norm_num [paths]
  | succ n =>
    have hall : (paths P (n+1)).toFinset ⊆ directedSet P east (n+1) ∪
        directedSet P west (n+1) ∪ directedSet P north (n+1) ∪ directedSet P south (n+1) := by
      intro w hw
      have hw' := List.mem_toFinset.mp hw
      obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp
        (show w.getLast? ≠ none by
          intro h
          exact nonempty ((List.getLast?_eq_none_iff.mp h) ▸ hw'))
      cases d <;> simp [hd,hw']
    refine (Nat.cast_le.mpr (card_le_card hall)).trans ?_
    have union (S T : Finset Path) : ((S ∪ T).card:ℝ) ≤ S.card + T.card := by
      exact_mod_cast card_union_le S T
    apply (union _ _).trans
    rw [show (4:ℝ)*(214/100)^(n+1) =
        (214/100:ℝ)^(n+1) + (214/100)^(n+1) +
        (214/100)^(n+1) + (214/100)^(n+1) by ring]
    apply add_le_add _ (directed_bound _ _ _)
    apply (union _ _).trans
    apply add_le_add _ (directed_bound _ _ _)
    exact (union _ _).trans (add_le_add (directed_bound _ _ _) (directed_bound _ _ _))

theorem word_bound {P : Mode} {m : ℕ} {S : Finset Path}
    (hm : m ≤ 104) (hs : S ⊆ (paths P m).toFinset) : S.card < radix := by
  have hu := (Rat.cast_lt (K := ℝ)).mpr (script_word_size m hm)
  push_cast at hu
  have h := (all_walks P m).trans_lt hu
  exact lt_of_le_of_lt (Finset.card_le_card hs) (by unfold radix; exact_mod_cast h)

def idx (m : ℕ) (a : ℤ) := ((offset m:ℤ)+a).toNat

def value (m : ℕ) (S : Finset Path) : ℕ :=
  ∑ w ∈ S, radix ^ idx m (area w)

def digit (m a z : ℕ) := (z >>> (120*(offset m+a))) % radix

private theorem low {m k : ℕ} {S : Finset Path} (hs : S.card < radix)
    (hl : ∀ w ∈ S, idx m (area w) < k) : value m S < radix^k := by
  cases k with
  | zero =>
    have hz : S = ∅ := eq_empty_iff_forall_not_mem.mpr fun w hw =>
      (Nat.not_lt_zero _) (hl w hw)
    simp [hz,value]
  | succ k =>
    calc
      _ ≤ S.card • radix^k := Finset.sum_le_card_nsmul S _ _ fun w hw =>
        Nat.pow_le_pow_right radix_pos (Nat.le_of_lt_succ (hl w hw))
      _ < _ := by
        rw [Nat.nsmul_eq_mul,pow_succ']
        exact Nat.mul_lt_mul_of_pos_right hs (pow_pos radix_pos _)

private theorem high {m k : ℕ} {S : Finset Path}
    (hh : ∀ w ∈ S, k ≤ idx m (area w)) :
    ∃ q, value m S = radix^k * ((S.filter fun w => idx m (area w) = k).card + radix*q) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [value]⟩
  | @insert w S hw ih =>
    obtain ⟨q,hq⟩ := ih fun u hu => hh u (mem_insert_of_mem hu)
    have h := hh w (mem_insert_self _ _)
    unfold value at hq ⊢
    rw [sum_insert hw,hq,filter_insert]
    rcases h.eq_or_lt with h|h
    · refine ⟨q,?_⟩
      rw [if_pos h.symm,← h,card_insert_of_not_mem (fun hw' => hw (mem_filter.mp hw').1)]
      ring
    · refine ⟨q + radix^(idx m (area w) - k - 1),?_⟩
      rw [if_neg h.ne']
      have he : radix^idx m (area w) = radix^k * (radix * radix^(idx m (area w)-k-1)) := by
        rw [← pow_succ',← pow_add,show k+(idx m (area w)-k-1+1) = idx m (area w) by omega]
      rw [he]
      ring

theorem digit_value {P : Mode} {m : ℕ} {S : Finset Path}
    (hm : m ≤ 104) (hs : S ⊆ (paths P m).toFinset) (a : ℕ) :
    digit m a (value m S) = (S.filter fun w => area w = a).card := by
  let k := offset m + a
  let L := S.filter fun w => ¬ k ≤ idx m (area w)
  let H := S.filter fun w => k ≤ idx m (area w)
  have hl : L ⊆ S := filter_subset _ _
  have hh : H ⊆ S := filter_subset _ _
  have h₁ : value m L < radix^k :=
    low (word_bound hm (hl.trans hs)) fun _ hw => lt_of_not_ge (mem_filter.mp hw).2
  obtain ⟨q,hq⟩ := high (m := m) (k := k) (S := H) fun _ hw => (mem_filter.mp hw).2
  have he : value m H + value m L = value m S := sum_filter_add_sum_filter_not _ _ _
  have hf : (H.filter fun w => idx m (area w) = k) =
      S.filter fun w => area w = a := by
    ext w
    simp only [H,mem_filter]
    constructor
    · rintro ⟨⟨hw,_⟩,he⟩
      have ha := area_offset (List.mem_toFinset.mp (hs hw))
      unfold idx k at he
      exact ⟨hw,by omega⟩
    · rintro ⟨hw,he⟩
      unfold idx k
      exact ⟨⟨hw,by omega⟩,by omega⟩
  rw [digit,← he,hq,hf,Nat.shiftRight_eq_div_pow,pow_mul]
  change ((radix^k * (_ + radix*q) + value m L) / radix^k) % radix = _
  rw [Nat.mul_add_div (pow_pos radix_pos k),Nat.div_eq_of_lt h₁,add_zero,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_bound hm ((filter_subset _ _).trans hs))]

def move (z : ℕ) (d : ℤ) : ℕ :=
  if 0 ≤ d then z <<< (120*d.toNat) else z >>> (120*(-d).toNat)

/-- Since the destination offset covers the enlarged area range, even a
right shift here is exact. -/
theorem shift_value {P : Mode} {m n : ℕ} {S : Finset Path} (hs : S ⊆ (paths P n).toFinset)
    {d : ℤ} (hd : ∀ w ∈ S, 0 ≤ (offset m:ℤ) + (area w + d)) :
    move (value n S) ((offset m:ℤ) - offset n + d) =
      ∑ w ∈ S, radix^idx m (area w+d) := by
  let j : ℤ := (offset m:ℤ) - offset n + d
  change move (value n S) j = _
  unfold move value
  split
  next hj =>
    rw [Nat.shiftLeft_eq,pow_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro w hw
    have ha := area_offset (List.mem_toFinset.mp (hs hw))
    change radix^_ * radix^_ = _
    rw [← pow_add]
    congr 1
    unfold j at hj ⊢
    unfold idx
    omega
  next hj =>
    rw [Nat.shiftRight_eq_div_pow,pow_mul]
    have he : (∑ w ∈ S, radix^idx n (area w)) =
        (∑ w ∈ S, radix^idx m (area w+d)) * radix^(-j).toNat := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro w hw
      have ha := hd w hw
      rw [← pow_add]
      congr 1
      unfold j at hj ⊢
      unfold idx
      omega
    rw [he]
    exact Nat.mul_div_cancel _ (pow_pos radix_pos _)

end Paper.DepthCount.Walk.Digits
