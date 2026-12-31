import Paper.NewBasic
import Paper.OperationalBinary

/-!
# Bit lengths for Theorems 1 and 2 with a binary input

The loop reads the stream to the first nonzero bit, so M need not be
the ceiling of the reciprocal. Use the feasibility condition at the
original ε for every allowed expansion. This includes the one-site
case of the basic theorem.
-/
set_option autoImplicit false
namespace Paper.NewBasic
open Real Paper.CyclePrecision Paper.OracleInput
open Paper.AccuracyInput (Represents read first_exists)
variable {n M : ℕ} {Z ε γ : ℝ}

theorem request_for_bracket (d : ℕ) (hZ : 0 < Z) (hn : 1 ≤ n)
    (he : 0 < ε) (hγ : γ ≤ 1) (hr : Sufficient Z n γ ε)
    (hl : 1 ≤ ε * M) (hu : (M : ℝ) ≤ 2 / ε) :
    request d n M ≤ digitFactor d Z * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl₁ := (scale_log hn he hl hu).trans (add_le_add_left
    (div_le_div_of_nonneg_right (log_linear hZ hn he hγ hr)
      (log_pos (by norm_num : (1 : ℝ) < 2)).le) 2)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.le_ceil ((6 : ℝ)*d + 11 + (1+1/Z)/log 2)) (Nat.cast_nonneg n))
  unfold request CycleColumns.precisionAt bits
  push_cast
  simp only [div_eq_mul_inv] at hl₁ ⊢
  linarith

/-- Both loss thresholds give a linear maximum precision and quadratic
randomness and tolerance-scan budgets, also at ε = 1. -/
theorem resources (d : ℕ) (hZ : 0 < Z) (hn : 1 ≤ n)
    (he : 0 < ε) (hγ : γ ≤ 1) (hr : Sufficient Z n γ ε)
    {b : ℕ → Bool} (hb : Represents b ε) :
    let R := read b (first_exists hb he)
    request d n R.1 ≤ digitFactor d Z * n ∧
    randomBits n R.1 ≤ 2 * digitFactor 0 Z * n^2 ∧
    R.2 ≤ 40 * (digitFactor d Z * n)^2 := by
  intro R
  obtain ⟨hl,hu,_,_⟩ := AccuracyInput.budget hb he (first_exists hb he)
  have hp := request_for_bracket d hZ hn he hγ hr hl hu
  refine ⟨hp,?_,(OperationalBinary.scan_cost (first_exists hb he) hn d).trans
    (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left hp 2))⟩
  have h := (noise_request 0 n R.1).trans (request_for_bracket 0 hZ hn he hγ hr hl hu)
  unfold randomBits
  exact (Nat.mul_le_mul_left (2*n)
    ((Nat.le_succ (bits n R.1)).trans h)).trans_eq (by ring)

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
variable {σ : ℕ → Fin 4} {d K L T j : ℕ}

/-- The time bound is pointwise, also for nonrandom gates and replies
whose dependence on the gates need not be measurable. No loss threshold
is used to pay for the computation. -/
theorem every_tape (d K T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ ε : ℝ} (U : Gates σ L d)
      (o : Service σ L d), 0 ≤ γ → γ ≤ 1 → o.Model U γ T j →
      ∀ (he : 0 < ε) (b : ℕ → Bool) (hb : Represents b ε),
      let R := read b (first_exists hb he)
      ∀ s : Tape L R.1, (R.2 : ℝ) + ((OperationalCost.run o K R.1 none s).2 : ℝ) ≤
        40 * (2 / ε + 1)^2 + 3 * B * (↑(L*L) + 2 / ε + 1)^q := by
  obtain ⟨B,q,h⟩ := Service.polynomial d K T j
  refine ⟨B,q,?_⟩
  intro σ L γ ε U o hγ hγ' ho he b hb R s
  obtain ⟨_,hu,_,hw⟩ := AccuracyInput.budget hb he (first_exists hb he)
  change (R.1 : ℝ) ≤ 2 / ε at hu
  apply add_le_add
  · have hscan : R.2 ≤ 40 * (R.1 + 1)^2 := hw
    have hscan' := (Nat.cast_le (α := ℝ)).mpr hscan
    push_cast at hscan'
    exact hscan'.trans (by gcongr)
  · have ht : (OperationalCost.run o K R.1 none s).2 ≤ 3 * (B * (L*L+R.1+1)^q) :=
      (OperationalCost.run_simulates o K R.1 s).2.trans
        (Nat.mul_le_mul_left 3 (h σ L R.1 U γ o hγ hγ' ho s))
    have ht' := (Nat.cast_le (α := ℝ)).mpr ht
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat, ← mul_assoc] at ht'
    exact ht'.trans (by gcongr)

/-- When the direct program selects full history, only the finite
precision error remains. This holds for each circuit and any noise
rate, including zero. -/
theorem full_history {U : Gates σ L d} {o : Service σ L d}
    (ho : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (he : 0 < ε) (hm : 1 ≤ ε * M) (hw : rows L K M = L) :
    tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d U))
      (LabelWords.empirical (fun s : Tape L M =>
        (OperationalCost.run o K M none s).1)) ≤ ε / 2 := by
  rw [(OperationalCost.laws o K M).2.1, ho.distribution_eq hγ hγ']
  apply (programLaw_tv (ho.supplied M) K hγ hγ').trans
  have hex (S : Finset (Site L)) :=
    AdaptiveWindow.full_history le_rfl (born_nonneg σ L d U) (born_sum σ L d U) S
  have hz : retainedTV σ L d L γ U = 0 := by simp [retainedTV, hex, tv]
  rw [hw, hz, zero_add]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
    (by positivity)) (by positivity)).trans (coin_budget (L*L) he hm)

/-- In particular the one-site boundary case never needs a conversion
between the two sufficient logarithmic rates. -/
theorem singleton {U : Gates σ 1 d} {o : Service σ 1 d}
    (ho : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hK : 0 < K)
    (he : 0 < ε) {b : ℕ → Bool} (hb : Represents b ε) :
    let M := (read b (first_exists hb he)).1
    tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ 1 d U))
      (LabelWords.empirical (fun s : Tape 1 M =>
        (OperationalCost.run o K M none s).1)) ≤ ε / 2 := by
  intro m
  apply full_history ho hγ hγ' he (AccuracyInput.budget hb he (first_exists hb he)).1
  change rows 1 K m = 1
  have hh := Nat.mul_pos hK (scale_pos (1*1) m)
  rw [rows]
  split <;> omega

end Paper.NewBasic
