import Paper.Seeded.ProductEffects
import Paper.Seeded.Readout

/-!
# Computational-basis readout of a depolarizing channel

The finite algorithm uses the original gate entries. The Pauli Kraus
formula gives the diagonal effects directly, with an independent fair
replacement. The proof never divides by the noise rate and also applies
at rates zero and one.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnNoise
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete Paper.Seeded.Sampler
open Paper.Seeded.FinitePrecision Paper.Seeded.ProductEffects

variable {L : ℕ} {γ : ℝ}

noncomputable def transition (γ : ℝ) (v x : Bool) : ℝ :=
  γ * bit (1/2) x + (1 - γ) * (if v = x then 1 else 0)

theorem entry (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x : Bool) (a b : Qubit) :
    let N := depolarizingChannel γ h0 h1
    (if x then effect1 N else effect0 N) a b =
      if a = b then (transition γ (qubitToBool a) x : ℂ) else 0 := by
  intro N
  have ht₀ : proj0.trace = 1 := by simp [Matrix.trace, Matrix.diag, proj0, Qubit, Fin.sum_univ_two]
  have ht₁ : proj1.trace = 1 := by simp [Matrix.trace, Matrix.diag, proj1, Qubit, Fin.sum_univ_two]
  cases x <;> simp only [N, Bool.false_eq_true, ↓reduceIte, effect0, effect1,
    adjoint_depolarizing, ht₀, ht₁, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  all_goals
    fin_cases a <;> fin_cases b <;>
      norm_num [transition, bit, qubitToBool, proj0, proj1] <;> ring

private theorem diagonal (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x : Site L → Bool)
    (ψ : State (Site L)) (a : Config (Site L)) :
    let N := depolarizingChannel γ h0 h1
    (∑ b : Config (Site L),
      star (ψ a) * (∏ v, (if x v then effect1 N else effect0 N) (a v) (b v)) * ψ b).re =
      ‖ψ a‖^2 * ∏ v, transition γ (qubitToBool (a v)) (x v) := by
  intro N
  rw [sum_eq_single a]
  · simp only [N, entry h0 h1, ↓reduceIte]
    rw [mul_right_comm, ← Complex.ofReal_prod, Complex.star_def, mul_comm _ (ψ a),
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro b _ h
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    have he : (if x v then effect1 N else effect0 N) (a v) (b v) = 0 :=
      (entry h0 h1 (x v) _ _).trans (if_neg (Ne.symm hv))
    rw [prod_eq_zero (mem_univ v) he, mul_zero, zero_mul]
  · exact fun h => False.elim (h (mem_univ a))

theorem to_readout (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ψ : State (Site L)) (x : Site L → Bool) :
    noisyBorn (depolarizingChannel γ h0 h1) ψ x =
      ∑ y, bornProb ψ y * ∏ v, transition γ (y v) (x v) := by
  unfold noisyBorn
  rw [Complex.re_sum, ← Equiv.sum_comp (configBoolEquiv (Site L))]
  apply sum_congr rfl
  intro y _
  have he (v : Site L) : qubitToBool ((configBoolEquiv _) y v) = y v :=
    congrFun ((configBoolEquiv (Site L)).symm_apply_apply y) v
  simpa only [he] using diagonal h0 h1 x ψ ((configBoolEquiv _) y)

/-- No rotation or diagonalization is required, even for entangled states. -/
theorem depolarizing (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ψ : State (Site L)) :
    noisyBorn (depolarizingChannel γ h0 h1) ψ =
      fill γ (1/2) (marginalDist (bornProb ψ)) := by
  funext x
  rw [to_readout h0 h1 ψ x, fill, push]
  simp_rw [push_marginalDist_fillKernel, transition, prod_add, mul_sum]
  rw [sum_comm, powerset_univ]
  apply sum_congr rfl
  intro S _
  unfold retained maskWeight
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  ring

/-- The approximate rate may lie on either side of the intended one.
The retained sampler law can depend arbitrarily on the retained set. -/
theorem mask_error {g γ : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (law : ∀ T : Finset (Site L), (↥T → Bool) → ℝ)
    (hn : ∀ T z, 0 ≤ law T z) (hs : ∀ T, ∑ z, law T z = 1) :
    tv (fill γ q law) (fill g q law) ≤ (↑(L*L) : ℝ) * |g - γ| := by
  rcases le_total g γ with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [sub_self, add_zero] using
      Readout.readout_tv law hn hs hg h hγ' hq le_rfl hq'
  · have he : tv (fill γ q law) (fill g q law) = tv (fill g q law) (fill γ q law) := by
      unfold tv
      congr 1
      exact sum_congr rfl fun _ _ => abs_sub_comm _ _
    rw [he, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [sub_self, add_zero] using
      Readout.readout_tv law hn hs hγ h hg' hq le_rfl hq'

theorem fair {b : ℕ} (hb : 1 ≤ b) : ((2^(b-1) : ℕ) : ℝ) / 2^b = 1/2 := by
  cases b with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp

/-- Clamp one signed numerator to the valid threshold range. -/
def clip (b : ℕ) (z : ℤ) : ℕ := min (2^b) z.toNat

theorem clip_le (b : ℕ) (z : ℤ) : clip b z ≤ 2^b := min_le_left _ _

theorem clip_nonexpansive {b : ℕ} {z : ℤ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    |(clip b z : ℝ)/2^b - γ| ≤ |(z : ℝ)/2^b - γ| := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  unfold clip
  by_cases hz : 0 ≤ z
  · have he : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rcases le_total z.toNat (2^b) with h|h
    · rw [min_eq_right h, he]
    · have hc : (2:ℝ)^b ≤ (z : ℝ) := by rw [← he]; exact_mod_cast h
      rw [min_eq_left h, Nat.cast_pow, Nat.cast_ofNat, div_self hp.ne',
        abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (sub_le_sub_right (one_le_div hp |>.mpr hc) γ).trans (le_abs_self _)
  · have hs : z ≤ 0 := le_of_not_ge hz
    have hc : (z : ℝ) / 2^b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hs) hp.le
    rw [Int.toNat_of_nonpos hs, min_eq_right (Nat.zero_le _), Nat.cast_zero, zero_div,
      abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr (hc.trans h0))]
    linarith

theorem clip_error {b : ℕ} {z : ℤ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (he : |(z : ℝ)/2^b - γ| ≤ 1/2^b) :
    |(clip b z : ℝ)/2^b - γ| ≤ 1/2^b :=
  (clip_nonexpansive h0 h1).trans he

/-- The requested additive accuracy bounds even the untrimmed word,
including slightly negative outputs and values just above one. -/
theorem clip_input_size {b : ℕ} {z : ℤ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (he : |(z : ℝ)/2^b - γ| ≤ 1/2^b) : z.natAbs ≤ 2^b + 1 := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp] at he
  have h : |(z : ℝ)| ≤ 2^b + 1 := by
    rw [abs_le] at he ⊢
    constructor <;> nlinarith
  rw [← Int.cast_abs, ← Int.cast_natAbs] at h
  exact_mod_cast h

theorem fair_le (b : ℕ) : 2^(b-1) ≤ (2:ℕ)^b :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

end Paper.Seeded.ColumnNoise
