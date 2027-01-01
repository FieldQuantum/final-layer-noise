import Paper.EffectValid
import Paper.OracleInputDyadic

/-!
# Sizes of the integer effect data and reduction of dyadic inputs

Only the real parts of the diagonals and one complex off-diagonal entry are
queried. Hermiticity holds by construction for the resulting integer matrix.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.HaarMeasure
namespace Code

variable {H : Code} {M : QubitChannel} {k : ℕ}

theorem entry_le (M : QubitChannel) (i j : Qubit) : ‖effect0 M i j‖ ≤ 2 := by
  obtain ⟨hl,hm,hh⟩ := lam_bounds M
  let U := eigenUnitary M
  have aux (s : Qubit) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
      ‖star (U.val s i) * (u : ℂ) * U.val s j‖ ≤ 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, norm_star]
    simpa only [one_mul] using
      mul_le_mul (mul_le_mul (unitary_entry_norm_le_one U s i) hv hu zero_le_one)
        (unitary_entry_norm_le_one U s j) (norm_nonneg _) (by norm_num)
  rw [original M, spectral, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_diagonal, Matrix.mul_diagonal]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (aux 0 _ (hl.trans hm) hh) (aux 1 _ hl (hm.trans hh))).trans
    (by norm_num)

theorem bound_word {u : ℝ} {z : ℤ} (hu : |u| ≤ 2)
    (h : |u - z / (2:ℝ)^k| ≤ 1 / 2^k) : z.natAbs < 2^(k+2) := by
  have hp : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have ht : |(z:ℝ)/2^k| < 4 := by
    rw [← sub_zero ((z:ℝ)/2^k)]
    refine (abs_sub_le _ u _).trans_lt ?_
    rw [abs_sub_comm _ u, sub_zero]
    linarith [one_div_le_one_div_of_le zero_lt_one hp]
  rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    div_lt_iff₀ (by positivity)] at ht
  have hn : (z.natAbs:ℝ) < (2:ℝ)^(k+2) := by
    rw [Int.cast_natAbs, Int.cast_abs, pow_add]
    linarith
  exact_mod_cast hn

theorem Valid.width (h : H.Valid M k) :
    H.a.natAbs < 2^(k+2) ∧ H.b.natAbs < 2^(k+2) ∧
      H.x.natAbs < 2^(k+2) ∧ H.y.natAbs < 2^(k+2) :=
  ⟨bound_word ((Complex.abs_re_le_norm _).trans (entry_le M 0 0)) h.tl,
   bound_word ((Complex.abs_re_le_norm _).trans (entry_le M 1 1)) h.br,
   bound_word ((Complex.abs_re_le_norm _).trans (entry_le M 0 1)) h.re,
   bound_word ((Complex.abs_im_le_norm _).trans (entry_le M 0 1)) h.im⟩

end Code
end Paper.EffectPrecision
