import Paper.ObservableCostDyadic

/-!
# Preparing the sample count and observable precision

The public inputs are the site count and an integer upper bound on inverse
accuracy. All shifts have constant lengths. The scan for the highest bit
uses a width chosen without any knowledge of the outputs.
-/

set_option autoImplicit false
namespace Paper.ObservableCost

def headerWidth (n M : ℕ) := n + 2*M + 16

def headerCost (n M : ℕ) := 2048 * (headerWidth n M + 1)^2

theorem product_room (n M : ℕ) : n * (512*M) < 2^headerWidth n M := by
  have hp : n * M < 2^(n+M) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  calc
    _ = n * M * (2:ℕ)^9 := by ring
    _ < (2:ℕ)^(n+M) * 2^9 := Nat.mul_lt_mul_of_pos_right hp (by decide)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold headerWidth; omega)

theorem repetitions_room (n M : ℕ) : repetitions M < 2^headerWidth n M := by
  have hp : M * M < 2^(M+M) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  calc
    _ = M * M * (2:ℕ)^2 := by unfold repetitions; ring
    _ < (2:ℕ)^(M+M) * 2^2 := Nat.mul_lt_mul_of_pos_right hp (by decide)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold headerWidth; omega)

theorem precision_room (n M : ℕ) : precision n M < 2^headerWidth n M := by
  have h : Nat.log2 (n * (512*M)) < headerWidth n M := by
    by_cases hz : n * (512*M) = 0
    · simp [hz,headerWidth]
    · exact (Nat.log2_lt hz).mpr (product_room n M)
  have hy := Nat.lt_two_pow_self (n := headerWidth n M - 1)
  have hz : 16 ≤ headerWidth n M := by unfold headerWidth; omega
  have hp : 2^headerWidth n M = (2:ℕ)^(headerWidth n M - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  unfold precision OracleInput.bits OracleInput.scale
  omega

/-- Compute both parameters, with a linear allowance for handling headers. -/
def header (n M : ℕ) : (ℕ × ℕ) × ℕ :=
  let W := headerWidth n M
  let s := TensorCost.Bit.mul W n M
  let t := TensorCost.Bit.shl W s.1 9
  let u := OracleInput.logScan W t.1
  let b := TensorCost.Bit.add W u.1 5
  let v := TensorCost.Bit.mul W M M
  let m := TensorCost.Bit.shl W v.1 2
  ((b.1,m.1), s.2+t.2+u.2+b.2+v.2+m.2+256*(W+1))

theorem header_spec (n M : ℕ) :
    (header n M).1 = (precision n M, repetitions M) ∧ (header n M).2 ≤ headerCost n M := by
  let W := headerWidth n M
  have hw : W = n + 2*M + 16 := rfl
  have hw' : W < 2^W := Nat.lt_two_pow_self
  have hn : n < 2^W := by omega
  have hm : M < 2^W := by omega
  obtain ⟨es,cs⟩ := TensorCost.Bit.mul_spec hn hm
  obtain ⟨ev,cv⟩ := TensorCost.Bit.mul_spec hm hm
  have hs : n*M < 2^W :=
    (Nat.mul_le_mul_left _ (show M ≤ 512*M by omega)).trans_lt (product_room n M)
  have hv : M*M < 2^W := by
    apply lt_of_le_of_lt _ (repetitions_room n M)
    unfold repetitions
    rw [sq]
    omega
  obtain ⟨et,ct⟩ := TensorCost.Bit.shl_spec hs 9
  obtain ⟨em,cm⟩ := TensorCost.Bit.shl_spec hv 2
  have et' := et.trans (show n*M*2^9 = n*(512*M) by ring)
  have em' := em.trans (show M*M*2^2 = repetitions M by unfold repetitions; ring)
  have ht : n*(512*M) < 2^W := product_room n M
  obtain ⟨eu,cu⟩ := OracleInput.logScan_spec ht
  obtain ⟨eb,cb⟩ := TensorCost.Bit.add_spec ((Nat.log2_le_self _).trans_lt ht)
    (show 5 < 2^W by omega)
  simp only [header,← show W = headerWidth n M from rfl,es,ev,et',em',eu,eb]
  constructor
  · simp [precision,OracleInput.bits,OracleInput.scale,Nat.add_assoc]
  · change _ ≤ 2048 * (W+1)^2
    nlinarith only [cs,ct,cu,cb,cv,cm]

end Paper.ObservableCost
