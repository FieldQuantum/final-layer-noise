import Paper.Seeded.BandAggregate
import Paper.Seeded.BandGeometry

/-!
# Physical decay rates in the band comparison

ArXiv supplement, `sm:bands`. A common rate must work for the window,
the capped loss count, and the conversion of the Bernoulli exponent to
physical size. All constants here are fixed before choosing L, w or γ.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandScale

open Real FinalLayer Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry
open Paper.Seeded.BandAggregate

noncomputable section

variable {d L w : ℕ}

/-- Inverse maximum block width. -/
def lam (d : ℕ) : ℝ := 1 / (D d : ℝ)

theorem lam_pos (hd : 1 ≤ d) : 0 < lam d :=
  one_div_pos.mpr (by exact_mod_cast D_pos hd)

abbrev Parameters (d : ℕ) := BandTail.Rates (blockCap d) (lam d)

/-- The complete-row density used in the trial estimate. -/
private def density (d : ℕ) : ℝ := 1 / (2 * (D d : ℝ))

/-- The third entry in the minimum pays for the scale D² used for both
L ≤ D² N and L² ≤ D² N². -/
def rate (R : Parameters d) : ℝ :=
  min (lam d / 2) (min R.κ (((1 - exp (-R.κ)) * density d / 2) / (2 * (D d : ℝ)^2)))

/-- A single geometric factor for each future row and each right column. -/
def corner (R : Parameters d) : ℝ := exp (-(1 - exp (-R.κ))/2)

private lemma loss_pos (R : Parameters d) : 0 < 1 - exp (-R.κ) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr R.decay))

theorem rate_pos (hd : 1 ≤ d) (R : Parameters d) : 0 < rate R := by
  have hp : 0 < (D d : ℝ) := by exact_mod_cast D_pos hd
  have hl := lam_pos hd
  have hκ := R.decay
  have he := loss_pos R
  unfold rate density
  positivity

theorem rate_le (R : Parameters d) : rate R ≤ lam d :=
  (min_le_left _ _).trans (half_le_self (by unfold lam; positivity))

theorem corner_pos (R : Parameters d) : 0 < corner R := exp_pos _

theorem corner_lt (R : Parameters d) : corner R < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (loss_pos R)) (by norm_num))

/-- The original deterministic factor is at most the per-trial contraction.
This follows from the very same η and κ used for the representative coupling. -/
private lemma base_le (R : Parameters d) : exp (-(1:ℝ)/3) ≤ exp (-R.κ) := by
  let v := exp (-(1:ℝ)/3)
  let r := (1+v)/2
  have hv : 0 < v := exp_pos _
  have hv1 : v ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by unfold r; linarith
  have hη : R.η ≤ R.η/r :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right R.pos.le hr1)
  calc
    v ≤ 1 - R.η + R.η*v := by
      linarith only [mul_nonneg (sub_nonneg.mpr R.le) (sub_nonneg.mpr hv1)]
    _ ≤ 1 - R.η + R.η/r*v := add_le_add le_rfl (mul_le_mul_of_nonneg_right hη hv.le)
    _ ≤ exp (-R.κ) := R.contract

private lemma rate_scale (hd : 1 ≤ d) (R : Parameters d) :
    2 * rate R * (D d : ℝ)^2 ≤ (1-exp (-R.κ)) * density d / 2 := by
  have hp : 0 < (D d : ℝ) := by exact_mod_cast D_pos hd
  rw [show 2 * rate R * (D d : ℝ)^2 = rate R * (2 * (D d : ℝ)^2) by ring]
  exact (le_div_iff₀ (by positivity : 0 < 2 * (D d : ℝ)^2)).mp
    ((min_le_right _ _).trans (min_le_right _ _))

/-- Averaging over complete earlier rows retains a summable geometric factor
even at a target with no complete earlier row. -/
theorem average {γ A : ℝ} (hd : 1 ≤ d) (hL : 12 * D d ≤ L) (hw : w ≤ L/4)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hA : 0 ≤ A) (R : Parameters d)
    (i : Site L) (F : ℕ → ℝ)
    (hF : ∀ k ≤ pastCount d w i, F k ≤ A *
      ((↑(L*L) : ℝ)^2 * exp (-(lam d/2)*w) +
        exp (-(1:ℝ)/3)^(futureCount d i + rightCount d i) * exp (-R.κ*(min k w : ℕ)))) :
    trials (1-(1-γ)^N_of_Ld L d) (pastCount d w i) F ≤
      majorant A (rate R) (corner R) γ d w i := by
  have hD : 1 ≤ (D d : ℝ) := by exact_mod_cast (show 1 ≤ D d from D_pos hd)
  have hρ : 0 ≤ density d := by unfold density; positivity
  have hside : (L : ℝ) ≤ (D d : ℝ) * N_of_Ld L d := by
    rw [mul_comm]
    exact_mod_cast blocks_cover hd (blocks_pos hd hL)
  have hside' : (L : ℝ) ≤ (D d : ℝ)^2 * N_of_Ld L d :=
    hside.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide)) (by positivity))
  have harea : (↑(L*L) : ℝ) ≤ (D d : ℝ)^2 * (N_of_Ld L d : ℝ)^2 := by
    rw [Nat.cast_mul, ← sq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hside _
  have hb : density d * N_of_Ld L d ≤ (↑(futureCount d i + pastCount d w i) : ℝ) := by
    rw [Nat.cast_add, add_comm]
    refine le_trans ?_ (complete_rows_real hd hL hw i).2
    rw [density, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show N_of_Ld L d ≤ L from Nat.div_le_self _ _)) (by positivity)
  have hκ : rate R ≤ R.κ := (min_le_right _ _).trans (min_le_left _ _)
  have h := BandTail.average_offset hg hg1 R.decay hρ (rate_pos hd R) hκ (rate_scale hd R)
    hside' harea (by omega : w ≤ L) hb hA F hF (base_le R)
  have hwin : exp (-(lam d/2)*w) ≤ exp (-rate R*w) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hwin (sq_nonneg _)) le_rfl) le_rfl) hA)

end
end Paper.Seeded.BandScale
