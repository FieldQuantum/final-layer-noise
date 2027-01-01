import Paper.DepthCountDigits

/-!
# Soundness of the supplementary vertex algorithm

The packed expression is evaluated by a two-layer recurrence with
immediate reversals removed. Prove the equality before natural-number
subtraction, so no truncation can hide a negative intermediate value.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Digits

open Finset Laurent

def vertices (P : Mode) (m : ℕ) (s t : ℤ) : Finset Path :=
  (paths P m).toFinset.filter fun w => x w = s ∧ y w = t

def packed (P : Mode) (m : ℕ) (s t : ℤ) := value m (vertices P m s t)

def test (m : ℕ) : Test := fun a => (radix^idx m a : ℕ)

def delta (m n : ℕ) : ℤ := (Kernel.offset m : ℤ) - Kernel.offset n

private theorem area_step {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    (area w).natAbs + (y w).natAbs ≤ Kernel.offset (n+1) := by
  have hy := y_le w
  have ha := area_bound w
  have hv' := (hv w).trans (length_path hw)
  have hu : 4*(h w*v w+v w) ≤ (n+1)*(n+1) := by
    rw [← hv']
    nlinarith [sq_nonneg ((h w:ℤ)+1-v w)]
  unfold Kernel.offset
  omega

theorem packed_cast (P : Mode) (m : ℕ) (s t : ℤ) :
    (packed P m s t : ℚ) = vertex P m s t (test m) := by
  rw [packed,value,vertices,Nat.cast_sum,Finset.sum_filter,List.sum_toFinset _ (paths_nodup P m)]
  rfl

private theorem shifted_cast (P : Mode) {m n : ℕ} (s t d : ℤ)
    (hd : (d = 0 ∧ n ≤ m) ∨ ((d = t ∨ d = -t) ∧ m = n+1)) :
    (move (packed P n s t) (delta m n + d) : ℚ) =
      vertex P n s t (fun a => test m (a+d)) := by
  have he (w : Path) (hw : w ∈ vertices P n s t) :
      0 ≤ (Kernel.offset m:ℤ) + (area w + d) := by
    obtain ⟨hw,_,hy⟩ := mem_filter.mp hw
    rcases hd with ⟨rfl,hn⟩|⟨he,rfl⟩
    · have ha := area_offset (List.mem_toFinset.mp hw)
      have := Pack.offset_mono hn
      omega
    · have ha := area_step (List.mem_toFinset.mp hw)
      omega
  rw [packed,delta,shift_value (P := P) (S := vertices P n s t) (filter_subset _ _) he,
    vertices,Nat.cast_sum,Finset.sum_filter,List.sum_toFinset _ (paths_nodup P n)]
  rfl

def advance (P : Mode) (n : ℕ) (prev : ℤ → ℤ → ℕ) (s t : ℤ) : ℕ :=
  let d := delta (n+1) n
  (if P.tangential t then move (prev (s-1) t) (d-t) + move (prev (s+1) t) (d+t)
    else 0) +
  (if vertical P s then move (prev s (t-1)) d + move (prev s (t+1)) d else 0)

theorem advance_cast (P : Mode) (n : ℕ) (s t : ℤ) :
    (advance P n (packed P n) s t : ℚ) = incoming P n s t (test (n+1)) := by
  have h0 (u : ℤ) : (move (packed P n s u) (delta (n+1) n):ℚ) =
      vertex P n s u (test (n+1)) := by
    simpa using (shifted_cast P (m := n+1) (n := n) s u 0 (.inl ⟨rfl,by omega⟩))
  have h1 := shifted_cast P (m := n+1) (n := n) (s-1) t (-t) (.inr ⟨.inr rfl,rfl⟩)
  have h2 := shifted_cast P (m := n+1) (n := n) (s+1) t t (.inr ⟨.inl rfl,rfl⟩)
  simp only [advance,incoming,Nat.cast_add,apply_ite (Nat.cast : ℕ → ℚ),Nat.cast_zero,h0,
    show delta (n+1) n - t = delta (n+1) n + -t by ring,h1,h2]
  rfl

def remove (P : Mode) (n : ℕ) (prev₂ : ℤ → ℤ → ℕ) (s t : ℤ) : ℕ :=
  (degree P s t - (if 2 < n+2 then 1 else 0)) *
    move (prev₂ s t) (delta (n+2) n)

theorem packed_zero (P : Mode) (s t : ℤ) :
    packed P 0 s t = if s = 0 ∧ t = 0 then 1 else 0 := by
  apply Nat.cast_injective (R := ℚ)
  rw [packed_cast,vertex_zero]
  split <;> simp [test,idx,Kernel.offset]

theorem packed_one (P : Mode) (s t : ℤ) :
    packed P 1 s t = advance P 0 (packed P 0) s t := by
  apply Nat.cast_injective (R := ℚ)
  rw [packed_cast,vertex_one,advance_cast]

theorem packed_step (P : Mode) (n : ℕ) (s t : ℤ) :
    packed P (n+2) s t + remove P n (packed P n) s t =
      advance P (n+1) (packed P (n+1)) s t := by
  have h0 : (move (packed P n s t) (delta (n+2) n):ℚ) =
      vertex P n s t (test (n+2)) := by
    simpa using (shifted_cast P (m := n+2) (n := n) s t 0 (.inl ⟨rfl,by omega⟩))
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add,packed_cast,remove,Nat.cast_mul,h0,advance_cast,vertex_step,sub_add_cancel]

def needed (L A m : ℕ) (s t : ℤ) : Bool :=
  decide (m + s.natAbs + t.natAbs ≤ L ∨ m + min s.natAbs t.natAbs ≤ A)

def possible (m : ℕ) (s t : ℤ) : Bool :=
  decide (s.natAbs+t.natAbs ≤ m ∧ s%2 = ((m:ℤ)+t)%2)

theorem impossible {m : ℕ} {s t : ℤ} (hn : possible m s t ≠ true) (P : Mode) :
    packed P m s t = 0 := by
  apply Nat.cast_injective (R := ℚ)
  rw [packed_cast,Nat.cast_zero]
  by_cases h : s.natAbs+t.natAbs ≤ m
  · apply mass_eq_zero
    intro w hw
    apply if_neg
    rintro ⟨rfl,rfl⟩
    exact hn (decide_eq_true ⟨h,x_parity hw⟩)
  · exact vertex_support P m s t _ (lt_of_not_ge h)

def visit (P : Mode) (L A : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0, s, t => if s = 0 ∧ t = 0 then 1 else 0
  | 1, s, t =>
      if needed L A 1 s t && possible 1 s t then
        advance P 0 (visit P L A 0) s t
      else 0
  | n+2, s, t =>
      if needed L A (n+2) s t && possible (n+2) s t then
        advance P (n+1) (visit P L A (n+1)) s t - remove P n (visit P L A n) s t
      else 0

private theorem advance_replace (P : Mode) {L A n : ℕ} {s t : ℤ}
    (hn : needed L A (n+1) s t)
    (ih : ∀ u v, needed L A n u v → visit P L A n u v = packed P n u v) :
    advance P n (visit P L A n) s t = advance P n (packed P n) s t := by
  unfold advance
  dsimp only
  simp only [needed,decide_eq_true_eq] at hn ih
  rw [ih (s-1) t (by omega), ih (s+1) t (by omega),
      ih s (t-1) (by omega), ih s (t+1) (by omega)]

theorem visit_eq (P : Mode) {L A n : ℕ} {s t : ℤ} (hn : needed L A n s t) :
    visit P L A n s t = packed P n s t := by
  induction n using Nat.twoStepInduction generalizing s t with
  | zero => rw [visit,packed_zero]
  | one =>
    rw [visit,hn,Bool.true_and]
    split
    · rw [packed_one]
      exact advance_replace _ hn (by intro _ _ _; rw [visit,packed_zero])
    · next h => exact (impossible h P).symm
  | more n ih ih' =>
    rw [visit,hn,Bool.true_and]
    split
    · have hn' : needed L A n s t := by
        simp only [needed,decide_eq_true_eq] at hn ⊢
        omega
      have hr : remove P n (visit P L A n) s t = remove P n (packed P n) s t := by
        unfold remove
        rw [ih hn']
      rw [hr,advance_replace P hn @ih',← packed_step,Nat.add_sub_cancel]
    · next h => exact (impossible h P).symm

theorem loop_digit {L A m : ℕ} (hl : m ≤ L) (hm : m ≤ 104) (a : ℕ) :
    digit m a (visit Kernel.horizontal L A m 0 0) =
    ((paths Kernel.horizontal m).toFinset.filter fun w =>
      x w = 0 ∧ y w = 0 ∧ area w = a).card := by
  have hn : needed L A m 0 0 := by simpa [needed] using (Or.inl hl : m ≤ L ∨ m ≤ A)
  rw [visit_eq _ hn,packed,digit_value (P := Kernel.horizontal) hm
      (show vertices Kernel.horizontal m 0 0 ⊆ _ from filter_subset _ _)]
  simp [vertices,filter_filter,and_assoc]

end Paper.DepthCount.Walk.Digits
