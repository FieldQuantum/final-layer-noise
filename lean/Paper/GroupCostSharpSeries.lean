import Paper.GroupCost
import Paper.ShellTransferSharp

/-! # The unread contribution with the full shell rate

This is the series in the grouped band comparison, SM S11. It is
bounded independently of the window length and physical grid size.
The term with the site-count prefactor is kept separate from the
geometric series of releases. -/
set_option autoImplicit false
namespace Paper.GroupCost
open Finset Real Paper.BandClosure Paper.GroupOrder
noncomputable section

variable {L N D w k : ℕ} {β : ℝ}

def sharpDiscount (β : ℝ) : ℝ := exp (-β/3)

theorem sharpDiscount_pos (β : ℝ) : 0 < sharpDiscount β := exp_pos _

theorem sharpDiscount_lt_one (hb : 0 < β) : sharpDiscount β < 1 :=
  exp_lt_one_iff.mpr (by linarith)

theorem sharpDiscount_le (hb : 1 ≤ β) : sharpDiscount β ≤ discount := by
  change exp (-β/3) ≤ exp (-(1:ℝ)/3)
  exact exp_le_exp.mpr (by linarith)

theorem sharpDiscount_pow (β : ℝ) (m : ℕ) :
    sharpDiscount β ^ m = exp (-β/3 * m) := by rw [sharpDiscount,← exp_nat_mul,mul_comm]

theorem sharp_series (hb : 0 < β) :
    (∑' q : ℕ, exp (-β/3 * q)) = (1-sharpDiscount β)⁻¹ := by
  simp_rw [← sharpDiscount_pow]
  exact (hasSum_geometric_of_lt_one (sharpDiscount_pos _).le
    (sharpDiscount_lt_one hb)).tsum_eq

/-- The first batch is uniformly bounded using M ≥ L/(2D). -/
theorem unread_first {M : ℕ} (hb : 1 ≤ β) (hM : L ≤ 2 * D * M) :
    sites L * exp (-β/3 * M) ≤ 72 * (D:ℝ)^2 := by
  have hm : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have hL : (L:ℝ) ≤ 2 * D * M := by exact_mod_cast hM
  have hh : (M:ℝ)/3 ≤ β/3 * M := by linarith [mul_le_mul_of_nonneg_right hb hm]
  have hx : ((M:ℝ)/3)^2 / 2 ≤ exp (β/3 * M) :=
    (le_trans (by linarith) (quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (M:ℝ)/3))).trans
      (exp_le_exp.mpr hh)
  rw [neg_div,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),sites,Nat.cast_pow]
  calc
    _ ≤ (2 * (D:ℝ) * M)^2 := pow_le_pow_left₀ (by positivity) hL _
    _ = 72 * (D:ℝ)^2 * (((M:ℝ)/3)^2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

theorem unread_contribution (G : Partition L N D) (hb : 1 ≤ β)
    (hk : k < N) (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (s t : ℕ) :
    exp (-β/3 * (↑(s+t) : ℝ)) *
      (sites L * exp (-β/3 * (outsideRows G w k).card) +
        (D:ℝ)^2 * ∑' q : ℕ, exp (-β/3 * q)) ≤
      (72 * (D:ℝ)^2 + (D:ℝ)^2 / (1-sharpDiscount β)) * exp (-β/3 * (↑(s+t) : ℝ)) := by
  rw [sharp_series (zero_lt_one.trans_le hb),← div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (unread_first hb (complete_rows_lower G hk hw hbig)) le_rfl)
    (exp_pos _).le

end
end Paper.GroupCost
