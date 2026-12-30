import Paper.TensorCostSampler

/-!
# Counters for the binary sampler

The running counter is instrumentation. Even if one stores it as a binary
integer, it and the final charge fit the advertised scratch space. The
bound includes the extra counters of the five-label sampler.
-/
set_option autoImplicit false
namespace Paper.TensorCost

private theorem small_linear (n : ℕ) : 8*(n+8)+1 ≤ 2^(n+8) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+8 = (n+8)+1 by omega, pow_succ]
    omega

/-- The cost of one multiplication may be quadratic in the word length.
The factor 8 leaves room to encode that count and all iteration counters. -/
private def eighth (L d r b : ℕ) : ℕ := 16*(d+1)*(L+1)^2*(r+b+1)

private theorem eighth_bound (L d r b : ℕ) :
    width L d r b + 1 ≤ 2^eighth L d r b := by
  have h : 8 ≤ eighth L d r b := by
    unfold eighth
    zify
    apply sub_nonneg.mp
    ring_nf
    positivity
  have he := small_linear (eighth L d r b-8)
  rw [Nat.sub_add_cancel h] at he
  exact le_trans (le_of_eq (by unfold width eighth; ring)) he

private def workExponent (L d r b : ℕ) : ℕ :=
  40 + (L+d+1)*16 + (bondBits L d+1)*2 + eighth L d r b * 2

private theorem work_room (L d r b : ℕ) : workExponent L d r b + 3 < width L d r b := by
  unfold workExponent width bondBits eighth
  zify
  apply sub_pos.mp
  ring_nf
  positivity

private theorem sampleBudget_pow (L d w r b : ℕ) :
    sampleBudget (stripDim L d w) L d r b ≤ 2^workExponent L d r b := by
  have h : stripDim L d w + 1 ≤ 2^(bondBits L d+1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add (stripDim_bits _ _ _) Nat.one_le_two_pow
  rw [sampleBudget, workExponent, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := L+d+1)).le _))
    (Nat.pow_le_pow_left h _)) (Nat.pow_le_pow_left (eighth_bound L d r b) _)

theorem sampleBudget_bits (L d w r b : ℕ) :
    8 * sampleBudget (stripDim L d w) L d r b < 2^width L d r b := by
  apply (Nat.mul_le_mul_left _ (sampleBudget_pow L d w r b)).trans_lt
  rw [show 8 = (2:ℕ)^3 by decide, ← pow_add, Nat.add_comm]
  exact Nat.pow_lt_pow_right (by decide) (work_room _ _ _ _)

theorem queryBudgetBits_le (D L d r b : ℕ) :
    queryBudgetBits D L d r b ≤ sampleBudget D L d r b := by
  unfold queryBudgetBits sampleBudget
  gcongr <;> omega

theorem labels_overhead (L d w r b : ℕ) :
    LabelWords.overhead L d r b ≤ 2 * sampleBudget (stripDim L d w) L d r b := by
  have hm : OracleInput.maskCost L ≤ wordBudget L d w := by
    have := OracleInput.budget_le L d w
    omega
  have hl : L * L ≤ OracleInput.maskCost L := by
    unfold OracleInput.maskCost
    nlinarith [sq_nonneg (L*L)]
  have hp : 512*(b+2) ≤ opCost (width L d r b) := by
    have hb : b < width L d r b := by
      have ht := magnitude_room L d r b
      have hw := digits_lt_width L d r b
      omega
    unfold opCost
    nlinarith
  unfold LabelWords.overhead
  rw [two_mul]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_right _ hm).trans (sampleBudget_bound _ _ _ _ _))
    ((Nat.mul_le_mul (hl.trans hm) hp).trans (sampleBudget_bound _ _ _ _ _))

theorem labels_budget_bits (L d w r b : ℕ) :
    LabelWords.budget (stripDim L d w) L d r b < 2^width L d r b := by
  unfold LabelWords.budget
  have := labels_overhead L d w r b
  have := sampleBudget_bits L d w r b
  omega

end Paper.TensorCost
