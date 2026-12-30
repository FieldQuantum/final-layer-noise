import Paper.IntegerQuery

/-! Direct readout on the one-site lattice at any depth. The only input to the
integer sampler is a signed dyadic approximation to the zero-outcome effect
entry. No gate or measurement-basis rotation is needed. -/
set_option autoImplicit false
namespace Paper.SingleQubit
open Finset FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.FinitePrecision Paper.IntegerQuery

/-- Clamp a signed numerator to the probability range before drawing. -/
def threshold (b : ℕ) (a : ℤ) : ℕ := min a.toNat (2 ^ b)

/-- One integer comparison on a uniform b-bit word. The result is the full string. -/
def sample (b : ℕ) (a : ℤ) (r : Fin (2 ^ b)) : Site 1 → Bool :=
  fun _ => decide (threshold b a ≤ r.val)

noncomputable section
variable {d : ℕ}

local instance : Unique (Site 1) where
  default := (0, 0)
  uniq _ := Subsingleton.elim _ _

def probZero (N : QubitChannel) : ℝ := (effect0 N 0 0).re

theorem probZero_bounds (N : QubitChannel) : 0 ≤ probZero N ∧ probZero N ≤ 1 := by
  simpa [probZero, quadForm, Fin.sum_univ_two] using
    quadForm_effect0_bounds N ![1, 0]

theorem empty_edges (d : ℕ) : circuitEdges 1 d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact (circuitEdges_proper he).1 (Subsingleton.elim _ _)

theorem state_eq (U : Gates 1 d) : circuitState 1 d U = ketZero (Site 1) := by
  have aux (es : List (Site 1 × Site 1)) (he : es = [])
      (V : Fin es.length → Gate EdgeSpace) :
      applyGateList (zipGates es V) (ketZero (Site 1)) = ketZero (Site 1) := by
    subst es
    rfl
  exact aux _ (empty_edges d) U

theorem noisyBorn_bit (N : QubitChannel) (U : Gates 1 d) (x : Site 1 → Bool) :
    noisyBorn N (circuitState 1 d U) x = bit (probZero N) (x default) := by
  rw [state_eq]
  unfold noisyBorn
  let z : Config (Site 1) := fun _ => 0
  rw [sum_eq_single z]
  · rw [sum_eq_single z]
    · have h := congrArg (fun M : Mat Qubit => (M 0 0).re) (effect0_add_effect1 N)
      simp only [Matrix.add_apply, Complex.add_re, Matrix.one_apply_eq, Complex.one_re] at h
      simp only [ketZero, z, ↓reduceIte, star_one, one_mul, mul_one, Fintype.prod_unique,
        bit, probZero]
      split
      · linarith
      · rfl
    · intro y _ hy
      simp [ketZero, show y ≠ (fun _ => 0) from hy]
    · simp
  · intro y _ hy
    simp [ketZero, show y ≠ (fun _ => 0) from hy]
  · simp

/-- Counting law of the executable draw on a uniform word. -/
def law (b : ℕ) (a : ℤ) (x : Site 1 → Bool) : ℝ :=
  ((univ.filter fun r => sample b a r = x).card : ℝ) / 2 ^ b

theorem law_bit (b : ℕ) (a : ℤ) (x : Site 1 → Bool) :
    law b a x = bit (threshold b a / (2 : ℝ)^b) (x default) := by
  have he (r : Fin (2^b)) : sample b a r = x ↔ decide (threshold b a ≤ r.val) = x default := by
    constructor
    · intro h
      exact congrFun h default
    · intro h
      funext i
      rw [Subsingleton.elim i default]
      exact h
  have hk : threshold b a ≤ 2 ^ b := min_le_right _ _
  unfold law
  simp only [he]
  cases x default
  · simp only [decide_eq_false_iff_not, not_le, word_count hk]
    rfl
  · simp only [decide_eq_true_eq, bit, ↓reduceIte]
    have h := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun r : Fin (2^b) => r.val < threshold b a)
    simp only [not_lt, word_count hk, card_univ, Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h, Nat.cast_pow,
      Nat.cast_ofNat, div_self (by positivity)]

theorem tv_eq (N : QubitChannel) (U : Gates 1 d) (b : ℕ) (a : ℤ) :
    tv (noisyBorn N (circuitState 1 d U)) (law b a) =
      |probZero N - threshold b a / (2 : ℝ)^b| := by
  let q := (threshold b a : ℝ) / 2^b
  have he : tv (noisyBorn N (circuitState 1 d U)) (law b a) = tv (bit (probZero N)) (bit q) := by
    unfold tv
    congr 1
    simp_rw [noisyBorn_bit, law_bit]
    exact Equiv.sum_comp (Equiv.funUnique (Site 1) Bool)
      (fun t => |bit (probZero N) t - bit q t|)
  rw [he, tv_bit, show 2 * probZero N - 1 - (2 * q - 1) = 2 * (probZero N - q) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 2 * |probZero N - q| / 2 = |probZero N - q|
  ring

/-- An approximate numerator may overshoot either endpoint. Clipping does not
increase its absolute error, which bounds the TV distance pointwise in U. -/
theorem tv_le (N : QubitChannel) (U : Gates 1 d) (b : ℕ) (a : ℤ) {ε : ℝ}
    (ha : |probZero N - (a : ℝ) / 2^b| ≤ ε) :
    tv (noisyBorn N (circuitState 1 d U)) (law b a) ≤ ε := by
  rw [tv_eq]
  obtain ⟨hp, hp'⟩ := probZero_bounds N
  have hd : (0 : ℝ) < 2^b := by positivity
  rcases le_or_gt a 0 with h | h
  · have hz : threshold b a = 0 := by simp [threshold, Int.toNat_of_nonpos h]
    have hneg : (a : ℝ) / 2^b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hd.le
    rw [hz, Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg hp]
    linarith [(abs_le.mp ha).2]
  have hc : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h.le
  unfold threshold
  rcases le_total a.toNat (2 ^ b) with hle | hge
  · rw [min_eq_left hle, hc]
    exact ha
  · have hbig : 1 ≤ (a : ℝ) / 2^b := by
      rw [le_div_iff₀ hd, one_mul, ← hc]
      exact_mod_cast hge
    rw [min_eq_right hge, Nat.cast_pow, Nat.cast_ofNat, div_self hd.ne',
      abs_of_nonpos (sub_nonpos.mpr hp')]
    linarith [(abs_le.mp ha).1]

/-- The dyadic accuracy requirement is attainable for every b, with the same
numerator valid for all depths. The executable draw accepts any such numerator. -/
theorem exists_numerator (N : QubitChannel) (b : ℕ) :
    ∃ a : ℤ, |probZero N - (a : ℝ) / 2^b| ≤ 1 / 2^b := by
  refine ⟨(⌊probZero N * 2^b⌋₊ : ℕ), ?_⟩
  rw [Int.cast_natCast]
  exact (down_bounds b (probZero_bounds N).1).2.2

/-- The existing precision budget at n = 1 suffices with a single uniform word.
No depth, spectral gap or minimum readout rate assumption is needed. -/
theorem single_site (N : QubitChannel) (U : Gates 1 d) {ε : ℝ} (hε : 0 < ε)
    (a : ℤ) (ha : |probZero N - (a : ℝ) / 2^(coinBits 1 ε)| ≤ 1 / 2^(coinBits 1 ε)) :
    tv (noisyBorn N (circuitState 1 d U)) (law (coinBits 1 ε) a) ≤ ε := by
  apply (tv_le N U _ a ha).trans
  have h := dyadic_budget (n := 1) (by decide) hε
  simp only [Nat.cast_one, one_mul] at h
  linarith [show (0 : ℝ) ≤ 2^1 * (1 / 2^(1 + coinBits 1 ε)) by positivity]

/-- Choose a single threshold for a given channel and accuracy, independently
of the depth and circuit. -/
theorem exists_single_site (N : QubitChannel) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℤ, ∀ d : ℕ, ∀ U : Gates 1 d,
      tv (noisyBorn N (circuitState 1 d U)) (law (coinBits 1 ε) a) ≤ ε := by
  obtain ⟨a, ha⟩ := exists_numerator N (coinBits 1 ε)
  exact ⟨a, fun _ U => single_site N U hε a ha⟩

/-- An entry oracle can supply both complex components. Only the signed real
numerator is needed in the sampler. -/
theorem tv_le_entry (N : QubitChannel) (U : Gates 1 d) (b : ℕ) (a c : ℤ) {ε : ℝ}
    (h : ‖effect0 N 0 0 - (⟨(a : ℝ) / 2^b, (c : ℝ) / 2^b⟩ : ℂ)‖ ≤ ε) :
    tv (noisyBorn N (circuitState 1 d U)) (law b a) ≤ ε := by
  apply tv_le
  exact (Complex.abs_re_le_norm _).trans h

/-- This formula covers both orders of the two readout eigenvalues. -/
theorem probZero_pauli (pI pX pY pZ : ℝ) (hI : 0 ≤ pI) (hX : 0 ≤ pX)
    (hY : 0 ≤ pY) (hZ : 0 ≤ pZ) (hsum : pI + pX + pY + pZ = 1) :
    probZero (pauliChannel pI pX pY pZ hI hX hY hZ hsum) = 1 - (pX + pY) := by
  simp [probZero, effect0, adjointChannel, pauliChannel, Fin.sum_univ_four,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, pauli, proj0,
    Real.mul_self_sqrt hI, Real.mul_self_sqrt hZ]
  linarith

/-- Regression case with probability 3/4 of a bit flip. The initial state is
the lower-eigenvalue input. A two-bit draw with numerator one is exact. -/
theorem pauli_three_quarters (U : Gates 1 d) :
    let N := pauliChannel (1/4) (3/4) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl
      (by norm_num)
    tv (noisyBorn N (circuitState 1 d U)) (law 2 1) = 0 := by
  dsimp only
  rw [tv_eq, probZero_pauli]
  norm_num [threshold]

end
end Paper.SingleQubit
