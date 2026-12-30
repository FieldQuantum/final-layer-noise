import Paper.OracleInputControl

/-!
# Initial word length for the integer parameter computation

The width depends on the length of the public reciprocal parameter
and the three public layout constants. Counting its binary digits
before the other operations requires no a priori bound on that input.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Paper.CycleColumns Paper.TensorCost

/-- Consume one low digit at each step. The returned length counts
positions from zero. The charge allows copies of the suffix and
an increment of its length counter. -/
def frame (m : ℕ) : ℕ × ℕ :=
  if h : m < 2 then (0,8)
  else
    let t := frame (m/2)
    (t.1+1,t.2+8*(t.1+2))
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem log_half {a : ℕ} (ha : 2 ≤ a) : (a/2).log2 + 1 = a.log2 := by
  have hd : a/2 ≠ 0 := by omega
  have ht : a ≠ 0 := by omega
  have hf : ∀ n : ℕ, (a/2).log2 < n ↔ a.log2 < n+1 := by
    intro n
    rw [Nat.log2_lt hd, Nat.log2_lt ht, pow_succ, Nat.div_lt_iff_lt_mul (by decide)]
  have h := hf a.log2
  have h' := hf ((a/2).log2 + 1)
  omega

theorem frame_spec (m : ℕ) : (frame m).1 = m.log2 ∧ (frame m).2 ≤ 16*(m.log2+1)^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [frame]
    split
    · have hl : m.log2 = 0 := by
        by_cases hm : m = 0
        · simp [hm]
        · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((Nat.log2_lt hm).mpr ‹_›))
      simp [hl]
    · obtain ⟨he,hc⟩ := ih (m/2) (Nat.div_lt_self (by omega) (by decide))
      rw [← log_half (show 2 ≤ m by omega)]
      simp only [he,true_and]
      nlinarith

def bootWidth (L d K M : ℕ) := L + d + K + (frame M).1 + 16

theorem frame_cost (L d K M : ℕ) :
    (frame M).2 ≤ opCost (bootWidth L d K M) := by
  apply (frame_spec M).2.trans
  simp only [opCost,bootWidth,(frame_spec _).1]
  gcongr
  · decide
  · omega

theorem bootWidth_mono (L d K : ℕ) {a b : ℕ} (h : a ≤ b) :
    bootWidth L d K a ≤ bootWidth L d K b := by
  have hl : a.log2 ≤ b.log2 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (h.trans_lt Nat.lt_log2_self))
  simp only [bootWidth, (frame_spec _).1]
  omega

theorem bootWidth_le (L d K M A : ℕ) :
    bootWidth L d K M ≤ setupWidth d K A (L*L) M := by
  have hh : L ≤ L*L := by nlinarith
  have hm := Nat.log2_le_self M
  simp only [bootWidth, (frame_spec _).1,setupWidth]
  omega

private theorem square_lt (L : ℕ) : L*L < 2^(L+1) := by
  induction L with
  | zero => decide
  | succ L ih =>
    by_cases h : 3 ≤ L
    · rw [pow_succ]
      nlinarith
    · have h' : L ≤ 2 := by omega
      interval_cases L <;> decide

theorem scalar_length (L M : ℕ) : scale (L*L) M ≤ L+1+(M.log2+1) := by
  by_cases h : L*L*M = 0
  · simp [scale,h]; omega
  unfold scale
  apply Nat.succ_le_of_lt
  rw [Nat.log2_lt h,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (square_lt L) Nat.lt_log2_self

/-- Simultaneous bounds including the extra guard bits used by
the gate-rotation variant of the sampler. -/
structure BootFits (L d K M w : ℕ) : Prop where
  side : L < 2^w
  depth : d < 2^w
  coefficient : K < 2^w
  inverse : M < 2^w
  literal : 16 < 2^w
  product : L*L*M < 2^w
  digit : bits (L*L) M + 1 < w
  proposed : K * scale (L*L) M < 2^w
  request : gateBits L d M + 12 < 2^w

theorem boot_fits (L d K M : ℕ) : BootFits L d K M (bootWidth L d K M) := by
  let w := bootWidth L d K M
  let u := L+d+K+M.log2+10
  have hu : u = L+d+K+M.log2+10 := rfl
  have hw : w = L+d+K+M.log2+16 := by simp only [w,bootWidth,(frame_spec _).1]
  have ht : w < 2^w := Nat.lt_two_pow_self
  have hv : bits (L*L) M + 1 < w := by
    have hm := scalar_length L M
    unfold bits
    omega
  have hn : L*L < 2^u :=
    (square_lt L).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : d*(L*L) < 2^u := by
    apply (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_two_pow_self (n := d)) (square_lt L)).trans_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : bits (L*L) M < 2^u := by
    have hm := scalar_length L M
    unfold bits
    exact lt_of_le_of_lt (by omega : scale (L*L) M + 4 ≤ u) Nat.lt_two_pow_self
  change BootFits L d K M w
  constructor
  · omega
  · omega
  · omega
  · exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · omega
  · apply (Nat.mul_lt_mul_of_lt_of_lt (square_lt L) (Nat.lt_log2_self (n := M))).trans_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact hv
  · have hs := (scalar_length L M).trans_lt Nat.lt_two_pow_self
    apply (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_two_pow_self (n := K)) hs).trans_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have he : 2^w = 2^u * 64 := by
      rw [show w = u+6 by omega,pow_add]
      rfl
    rw [he]
    unfold gateBits GatePrecision.precision
    omega

end Paper.OracleInput
