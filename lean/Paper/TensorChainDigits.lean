import Paper.TensorChainBudget

/-!
# Explicit word operations for extracting a column digit

A row has radix 4^(d+1) and each time in that row has radix 4.
The reader below uses only comparisons, natural arithmetic, three small
power loops, and six divisions or remainders. The intermediate powers are
bounded by the column dimension.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open FinalLayer Paper.Circuit

variable {L d : ℕ}

/-- Multiplication loop for integer powers. -/
def powers (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 =>
    let z := powers b n
    (z.1 * b, z.2 + 1)

theorem powers_spec (b n : ℕ) : powers b n = (b^n, n) := by
  induction n with
  | zero => simp [powers]
  | succ n ih => rw [powers, ih, pow_succ]

/-- Read one pair of bits. The fixed charges include interval tests and
row offsets, the two division/remainder pairs and the final bit split. -/
def digitAt (w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (r : Fin L)
    (t : Fin (d+1)) : (Qubit × Qubit) × ℕ :=
  if inside w d i r then
    let radix := powers 4 (d+1)
    let col := powers radix.1 (r.val - base w d i)
    let time := powers 4 t.val
    let history := k.val / col.1 % radix.1
    let digit : Fin 4 := ⟨history / time.1 % 4, Nat.mod_lt _ (by decide)⟩
    ((finProdFinEquiv (m := 2) (n := 2)).symm digit,
      radix.2 + col.2 + time.2 + 20)
  else (0, 12)

theorem digitAt_value (w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (r : Fin L)
    (t : Fin (d+1)) :
    (digitAt w d i k r t).1 = readWire w d i k r t := by
  by_cases h : inside w d i r
  · simp only [digitAt, if_pos h, powers_spec, readWire, dif_pos h]
    rfl
  · rw [digitAt, if_neg h, readWire, dif_neg h]
    rfl

theorem digitAt_cost (w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (r : Fin L)
    (t : Fin (d+1)) :
    (digitAt w d i k r t).2 ≤ digitCost L d := by
  unfold digitAt digitCost
  split <;> simp only [powers_spec] <;> omega

theorem height_pos (w d : ℕ) (i : Site L) : 0 < height w d i := by
  unfold height base
  omega

theorem radix_le_dim (w d : ℕ) (i : Site L) : 4^(d+1) ≤ dim w d i := by
  have h : 1 ≤ height w d i := height_pos w d i
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 4 ^ (d+1) by positivity) h

/-- Every product in a radix, row or time power loop fits in the same
unsigned word as the dimension. The dimension itself may need a carry bit. -/
theorem digit_power_bounds (w d : ℕ) (i : Site L) (r : Fin L) (hr : inside w d i r)
    (t : Fin (d+1)) :
    (∀ n ≤ d+1, (powers 4 n).1 ≤ dim w d i) ∧
    (∀ n ≤ r.val - base w d i, (powers (4^(d+1)) n).1 ≤ dim w d i) ∧
    (∀ n ≤ t.val, (powers 4 n).1 ≤ dim w d i) := by
  simp only [powers_spec]
  have ha (n : ℕ) (hn : n ≤ d+1) := (Nat.pow_le_pow_right
    (show 0 < 4 by decide) hn).trans (radix_le_dim w d i)
  exact ⟨ha, fun _ hn => Nat.pow_le_pow_right (by positivity) (hn.trans hr.2.le),
    fun n hn => ha n (hn.trans t.isLt.le)⟩

/-- Divisions and remainders used in the decoder never increase their
unsigned dividend. This also bounds both projections of the final digit. -/
theorem digit_div_bound {D u : ℕ} (hu : u ≤ D) (m n : ℕ) :
    u / m ≤ D ∧ u / m % n ≤ D :=
  ⟨(Nat.div_le_self _ _).trans hu,
   (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hu)⟩

end Paper.TensorChain
