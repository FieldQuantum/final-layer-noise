import Paper.AccuracyInput

/-!
# A finite scan for the accuracy parameter

Read binary fractional digits left to right, stopping at the first one.
Use a ripple-carry increment, then shift a one left by the number of
digits read. Four additional bit steps pay for control of each digit
and the sequential input head. The existence proof is erased.
-/
set_option autoImplicit false
namespace Paper.AccuracyInput
open Paper.TensorCost
variable {b : ℕ → Bool} {ε : ℝ} {i n : ℕ}

def bump (i : ℕ) : ℕ × ℕ := Bit.add (i+1) i 1

theorem bump_spec (i : ℕ) : (bump i).1 = i+1 ∧ (bump i).2 ≤ 32*(i+2) :=
  Bit.add_spec (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_succ i))) ((Nat.le_add_left 1 i).trans_lt Nat.lt_two_pow_self)

private theorem advance (h : ∃ j, b j = true) (hi : i ≤ Nat.find h) (t : b i ≠ true) :
    (bump i).1 ≤ Nat.find h ∧ Nat.find h - (bump i).1 < Nat.find h - i := by
  have hx : i ≠ Nat.find h := fun e => t (e.symm ▸ Nat.find_spec h)
  rw [(bump_spec i).1]
  omega

def scan (b : ℕ → Bool) (h : ∃ j, b j = true) (i : ℕ) (hi : i ≤ Nat.find h) : ℕ × ℕ :=
  let a := bump i
  if ht : b i = true then
    let r := Bit.shl 1 1 a.1
    (r.1, r.2 + a.2 + 4)
  else
    let r := scan b h a.1 (advance h hi ht).1
    (r.1, r.2 + a.2 + 4)
termination_by Nat.find h - i
decreasing_by exact (advance h hi ht).2

/-- The second output is the charged work until the first one. -/
def read (b : ℕ → Bool) (h : ∃ j, b j = true) : ℕ × ℕ :=
  scan b h 0 (Nat.zero_le _)

private theorem scan_spec (h : ∃ j, b j = true) (hi : i ≤ Nat.find h)
    (hn : i+n = Nat.find h) :
    (scan b h i hi).1 = 2^(Nat.find h + 1) ∧
      (scan b h i hi).2 ≤ (n+1) * (40*(Nat.find h + 2)) := by
  induction n generalizing i with
  | zero =>
    have he : i = Nat.find h := by omega
    subst i
    rw [scan]
    simp only [dif_pos (Nat.find_spec h), Nat.zero_add, one_mul]
    obtain ⟨hv,ht⟩ := bump_spec (Nat.find h)
    rw [hv]
    obtain ⟨h₁,h₂⟩ := Bit.shl_spec (by decide : 1 < 2^(1:ℕ)) (Nat.find h+1)
    rw [h₁, one_mul]
    exact ⟨rfl, by omega⟩
  | succ n ih =>
    have ht := Nat.find_min h (m := i) (by omega)
    obtain ⟨hv,hw⟩ := bump_spec i
    obtain ⟨he,hl⟩ := ih (advance h hi ht).1 (by omega)
    rw [scan]
    simp only [dif_neg ht]
    refine ⟨he, ?_⟩
    rw [Nat.succ_mul]
    omega

theorem read_spec (h : ∃ j, b j = true) :
    (read b h).1 = 2^(Nat.find h + 1) ∧
    (read b h).2 ≤ (Nat.find h+1) * (40*(Nat.find h + 2)) :=
  scan_spec h (Nat.zero_le _) (Nat.zero_add _)

theorem first_segment (h : ∃ j, b j = true) {c : ℕ → Bool}
    (hc : ∃ j, c j = true) (agree : ∀ j ≤ Nat.find h, c j = b j) :
    Nat.find hc = Nat.find h ∧ (read c hc).1 = (read b h).1 := by
  have e : Nat.find hc = Nat.find h := by
    refine (Nat.find_eq_iff hc).mpr ⟨?_, ?_⟩
    · rw [agree _ le_rfl]
      exact Nat.find_spec h
    · intro j hj
      rw [agree j hj.le]
      exact Nat.find_min h hj
  exact ⟨e, by rw [(read_spec h).1, (read_spec hc).1, e]⟩

/-- The leading bit gives both the reciprocal bracket and the number
of digits read, including for the two encodings at each dyadic point. -/
theorem budget (h : Represents b ε) (he : 0 < ε) (hx : ∃ i, b i = true) :
    1 ≤ ε * (read b hx).1 ∧ ((read b hx).1 : ℝ) ≤ 2 / ε ∧
      (Nat.find hx : ℝ) + 1 ≤ Real.log (2/ε) / Real.log 2 ∧
      (read b hx).2 ≤ 40 * ((read b hx).1 + 1)^2 := by
  obtain ⟨hv,ht⟩ := read_spec hx
  have hfirst := leading h (Nat.find_spec hx) (fun _ lt => Nat.find_min hx lt)
  have e : (2:ℝ)^(Nat.find hx+1) ≤ 2 / ε :=
    (le_div_iff₀ he).mpr ((mul_comm _ ε).trans_le hfirst.2)
  rw [hv]
  push_cast
  refine ⟨hfirst.1, e, ?_, ?_⟩
  · apply (le_div_iff₀ (Real.log_pos (show (1:ℝ) < 2 by norm_num))).mpr
    have hlog := Real.log_le_log (by positivity) e
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  · have hi := Nat.lt_two_pow_self (n := Nat.find hx+1)
    have hle : Nat.find hx + 2 ≤ 2^(Nat.find hx+1)+1 := by omega
    have hl := Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) hle) (Nat.mul_le_mul_left 40 hle)
    exact (ht.trans hl).trans_eq (by ring)

end Paper.AccuracyInput
