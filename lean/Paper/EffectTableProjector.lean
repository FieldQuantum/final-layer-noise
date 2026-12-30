import Paper.EffectRotation
import Mathlib.Data.Matrix.Rank

/-!
# The spectral projector in the finite-precision basis construction

This identifies the upper projector as a conjugate of the standard
rank-one projector. The identity with the quotient of the shifted input
matrix holds at every entry precision in the separated-gap branch.
-/

set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete
noncomputable section

def upperProjector (W : Gate Qubit) : Mat Qubit := star W.val * proj0 * W.val

theorem upperProjector_apply (W : Gate Qubit) (i j : Qubit) :
    upperProjector W i j = star (W.val 0 i) * W.val 0 j := by
  simp [upperProjector,proj0,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]

theorem upperProjector_hermitian (W : Gate Qubit) : (upperProjector W).IsHermitian := by
  change star (upperProjector W) = _
  rw [upperProjector,Matrix.star_mul,Matrix.star_mul,star_star,
    show star proj0 = proj0 from proj0_isHermitian,mul_assoc]

theorem upperProjector_idempotent (W : Gate Qubit) :
    upperProjector W * upperProjector W = upperProjector W := by
  have hp : proj0 * proj0 = proj0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj0,Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ = star W.val * (proj0 * (W.val * star W.val) * proj0) * W.val := by
      simp only [upperProjector,mul_assoc]
    _ = _ := by rw [W.prop.2,mul_one,hp,upperProjector]

theorem upperProjector_rank (W : Gate Qubit) : (upperProjector W).rank = 1 := by
  classical
  have he : proj0 = Matrix.diagonal ![(1:ℂ),0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj0]
  have hr : proj0.rank = 1 := by
    rw [he,Matrix.rank_diagonal,Fintype.card_eq_one_iff]
    refine ⟨⟨0,one_ne_zero⟩,?_⟩
    rintro ⟨j,hj⟩
    fin_cases j
    · rfl
    · exact (hj rfl).elim
  have hc : W.val * upperProjector W * star W.val = proj0 := by
    calc
      _ = (W.val * star W.val) * proj0 * (W.val * star W.val) := by
        simp only [upperProjector,mul_assoc]
      _ = _ := by rw [W.prop.2,one_mul,mul_one]
  rw [← hr]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← hc]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem spectral_projector (W : Gate Qubit) (a b : ℝ) :
    spectral W a b = (b:ℂ) • (1:Mat Qubit) +
      ((a-b:ℝ):ℂ) • upperProjector W := by
  have he : Matrix.diagonal ![(a:ℂ),(b:ℂ)] =
      (b:ℂ) • (1:Mat Qubit) + ((a-b:ℝ):ℂ) • proj0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj0]
  rw [spectral,he,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,mul_one,W.prop.1,upperProjector]

/-- The squared length of a projector column is the diagonal entry. -/
theorem upperProjector_mass (W : Gate Qubit) (j : Qubit) :
    mass (fun i => upperProjector W i j) = (upperProjector W j j).re := by
  have he : star (upperProjector W) * upperProjector W = upperProjector W := by
    rw [show star (upperProjector W) = _ from upperProjector_hermitian W,
      upperProjector_idempotent]
  have hd := congrArg (fun M : Mat Qubit => (M j j).re) he
  simpa [mass,Matrix.mul_apply,Matrix.star_apply,Complex.conj_mul',← Complex.ofReal_pow] using hd

namespace Code

/-- The basis used by the numerical algorithm has this exact top
projector as long as the exact integer test selects the pivot. -/
theorem projector_formula (H : Code) (k : ℕ) (hg : 64 < H.rad) :
    upperProjector H.basis =
      (((H.plus/2^k - H.minus/2^k:ℝ):ℂ)⁻¹) •
        (H.matrix k - ((H.minus/2^k:ℝ):ℂ) • (1:Mat Qubit)) := by
  have hp : 0 < H.plus/2^k - H.minus/2^k :=
    lt_trans (by positivity) (lt_of_not_ge fun h => (not_le.mpr hg) ((H.small_iff k).mpr h))
  have hx : ((H.plus/2^k - H.minus/2^k:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [basis,if_neg (not_le.mpr hg),matrix_spec,spectral_projector,add_sub_cancel_left,
    inv_smul_smul₀ hx]

end Code
end
end Paper.EffectPrecision
