import Paper.WalshProductPhysical
import Mathlib.Analysis.Matrix

/-!
# Singular values and the two Frobenius bounds

We use the singular values in their defining form as square roots
of the eigenvalues of the positive Gram matrix. This also records
the exact real-transpose identity with the order used in S7.
-/

set_option autoImplicit false
namespace Paper.WalshProduct
open Matrix Finset
noncomputable section

theorem H_transpose (m : ℕ) : H m * (H m)ᵀ = (2^m:ℂ) • 1 := by
  have ht : (H m)ᵀ = H m := by
    ext x y
    simp [H,value,Nat.mul_comm]
  rw [ht]
  simpa only [H_hermitian] using H_gram m

private theorem scalar_eigenvalues {N : Type} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (h : A.IsHermitian) {t : ℝ} (e : A = (t:ℂ) • 1) (i : N) :
    h.eigenvalues i = t := by
  let U : Matrix N N ℂ := h.eigenvectorUnitary
  have he : star U * A * U = (t:ℂ) • 1 := by
    rw [e,Matrix.mul_smul,Matrix.mul_one,smul_mul_assoc]
    exact congrArg (fun x : Matrix N N ℂ => (t:ℂ) • x) (unitary.star_mul_self_of_mem
      h.eigenvectorUnitary.prop)
  have hd := h.star_mul_self_mul_eq_diagonal.symm.trans he
  apply Complex.ofReal_injective
  have hii := congrArg (fun D : Matrix N N ℂ => D i i) hd
  simpa using hii

theorem singular_values (m : ℕ) (i : Bits m) :
    Real.sqrt ((isHermitian_mul_conjTranspose_self (H m)).eigenvalues i) =
      Real.sqrt ((2:ℝ)^m) := by
  apply congrArg Real.sqrt
  apply scalar_eigenvalues
  simpa only [H_hermitian,Complex.ofReal_pow,Complex.ofReal_ofNat] using H_gram m

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem frobenius_energy {n : Type} [Fintype n] (D : Matrix n n ℂ) :
    ‖D‖^2 = energy D := by
  rw [Matrix.frobenius_norm_def,←Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,energy]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem frobenius_bounds {m r : ℕ} {η : ℝ} (A : Matrix (Bits m) (Bits m) ℂ)
    (hr : A.rank ≤ r) (ha : ∀ i j, ‖H m i j - A i j‖ ≤ η) :
    (2^m:ℝ) * (2^m - r) ≤ ‖H m - A‖^2 ∧ ‖H m - A‖^2 ≤ ((2^m:ℝ)^2)*η^2 := by
  rw [frobenius_energy]
  refine ⟨le_trans ?_ (energy_lower A),?_⟩
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hr) _) (by positivity)
  · have h := energy_upper (D := H m - A) ha
    simpa only [card_bits, Nat.cast_pow, Nat.cast_ofNat] using h

end
end Paper.WalshProduct
