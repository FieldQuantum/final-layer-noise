import Paper.AccuracyInput

/-!
# A finite tolerance test for the high-error regime

For fixed depth, k is a program constant. The prefix loop can be unrolled
into k successive input cells. Each cell updates a one-bit conjunction.
We charge eight bit steps for reading, conjunction, advancing and returning
the head, plus one for initialization. The test never compares the true
real tolerance to a rational. At an endpoint the two binary expansions may
lead to different branches, both of which satisfy their required bound.
-/

set_option autoImplicit false
namespace Paper.NewMain
open Paper.AccuracyInput

def «prefix» (b : ℕ → Bool) : ℕ → Bool × ℕ
  | 0 => (true, 1)
  | k+1 =>
    let r := «prefix» b k
    (r.1 && b k, r.2 + 8)

theorem prefix_cost (b : ℕ → Bool) (k : ℕ) : («prefix» b k).2 = 8*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change («prefix» b k).2 + 8 = 8*(k+1)+1
    omega

variable {b b' : ℕ → Bool} {ε δ : ℝ} {k : ℕ}

/-- The test reads no information beyond the first k input cells. -/
theorem prefix_congr (h : ∀ i < k, b i = b' i) : «prefix» b k = «prefix» b' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [«prefix», «prefix», ih (fun i hi => h i (by omega)), h k (by omega)]

theorem prefix_spec (b : ℕ → Bool) (k : ℕ) :
    binaryPrefix b k + 1 ≤ 2^k ∧
    ((«prefix» b k).1 = true ↔ binaryPrefix b k + 1 = 2^k) := by
  induction k with
  | zero => simp [«prefix», binaryPrefix]
  | succ k ih =>
    rw [«prefix», binaryPrefix, pow_succ]
    simp only [Bool.and_eq_true, ih.2]
    cases b k <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true,
      and_false, and_true, false_iff] <;> omega

noncomputable def cap (k : ℕ) : ℝ := 1 - 1/(2:ℝ)^k

theorem cap_range (hk : 0 < k) : 0 < cap k ∧ cap k < 1 := by
  have h : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) hk.ne'
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h), sub_lt_self _ (by positivity)⟩

theorem prefix_high (hb : Represents b ε) (hp : («prefix» b k).1 = true) : cap k ≤ ε := by
  have h : (binaryPrefix b k : ℝ) + 1 = 2^k := by
    exact_mod_cast (prefix_spec b k).2.mp hp
  rw [cap, ← mul_le_mul_iff_of_pos_right (show 0 < (2:ℝ)^k by positivity),
    sub_mul, div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  linarith only [h, (hb k).1]

theorem prefix_low (hb : Represents b ε) (hp : («prefix» b k).1 = false) : ε ≤ cap k := by
  have hn : binaryPrefix b k + 1 ≠ 2^k := fun h =>
    Bool.false_ne_true (hp.symm.trans ((prefix_spec b k).2.mpr h))
  have h : (binaryPrefix b k : ℝ) + 1 + 1 ≤ 2^k := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne (prefix_spec b k).1 hn)
  rw [cap, ← mul_le_mul_iff_of_pos_right (show 0 < (2:ℝ)^k by positivity),
    sub_mul, div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  linarith only [h, (hb k).2]

/-- A positive integer bound for twice the reciprocal overlap suffices.
Only its bit length is scanned, independently of the input tolerance. -/
theorem cutoff_from_budget (hδ : 0 < δ) {D : ℕ} (hD : 2 / δ ≤ D) :
    let k := D.log2 + 1
    0 < k ∧ 1/(2:ℝ)^k ≤ δ/2 ∧ 1 - δ/2 ≤ cap k := by
  intro k
  have hbig : (D:ℝ) < 2^k := by exact_mod_cast Nat.lt_log2_self (n := D)
  have h : 1/(2:ℝ)^k ≤ δ/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(div_lt_iff₀ hδ).mp (hD.trans_lt hbig)]
  exact ⟨Nat.succ_pos _,h,sub_le_sub_left h 1⟩

theorem choose_cutoff (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ 1/(2:ℝ)^k ≤ δ/2 ∧ 1 - δ/2 ≤ cap k :=
  ⟨_, cutoff_from_budget hδ (Nat.le_ceil (2/δ))⟩

end Paper.NewMain
