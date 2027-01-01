import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Entrywise approximation of a square matrix with orthogonal rows

ArXiv supplement, "Beyond tensor products", lines 2053–2058. We use the
adjoints of H and A, so the hypothesis H Hᴴ = N I applies directly. Each
orthonormal vector of the kernel of Aᴴ contributes N to the squared error.
Bessel's inequality on each column bounds their sum by the squared
Frobenius norm, without choosing eigenvectors of the approximant.
-/

set_option autoImplicit false
namespace Paper.Seeded.WalshRank

open Finset Matrix Module
open scoped InnerProductSpace Matrix ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma scaled_norm (H : Matrix I I ℂ)
    (hH : H * Hᴴ = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ))
    (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    ‖Hᴴ.toEuclideanLin v‖^2 = (Fintype.card I : ℝ) := by
  have hmul : H.toEuclideanLin (Hᴴ.toEuclideanLin v) = (Fintype.card I : ℂ) • v := by
    apply (WithLp.equiv 2 (I → ℂ)).injective
    rw [piLp_equiv_toEuclideanLin_apply, piLp_equiv_toEuclideanLin_apply,
      mulVec_mulVec, hH, smul_mulVec_assoc, one_mulVec]
    rfl
  have hinner := LinearMap.adjoint_inner_left H.toEuclideanLin (Hᴴ.toEuclideanLin v) v
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at hinner
  simpa [← Complex.ofReal_pow] using congrArg Complex.re hinner

/-- Bessel on a single column. -/
private lemma column {J : Type} [Fintype J] (B : Matrix I I ℂ)
    (v : J → EuclideanSpace ℂ I) (hv : Orthonormal ℂ v) (j : I) :
    ∑ k, ‖Bᴴ.toEuclideanLin (v k) j‖^2 ≤ ∑ i, ‖B i j‖^2 := by
  let c : EuclideanSpace ℂ I := (WithLp.equiv 2 (I → ℂ)).symm (fun i => B i j)
  have he (k : J) : ‖Bᴴ.toEuclideanLin (v k) j‖ = ‖⟪v k, c⟫_ℂ‖ := by
    rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  simp_rw [he]
  refine (hv.sum_inner_products_le c).trans_eq ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- The lower Frobenius estimate, using the actual nullity of Aᴴ. -/
theorem frobenius_lower (H A : Matrix I I ℂ)
    (hH : H * Hᴴ = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ)) :
    (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - A.rank) ≤
      ∑ i, ∑ j, ‖H i j - A i j‖^2 := by
  let K := LinearMap.ker Aᴴ.toEuclideanLin
  let b := stdOrthonormalBasis ℂ K
  let v := fun k => (b k : EuclideanSpace ℂ I)
  have hv : Orthonormal ℂ v := b.orthonormal
  have hdim : A.rank + finrank ℂ K = Fintype.card I := by
    have h := LinearMap.finrank_range_add_finrank_ker Aᴴ.toEuclideanLin
    rw [finrank_euclideanSpace] at h
    rw [← A.rank_conjTranspose, Matrix.rank_eq_finrank_range_toLin _
      (EuclideanSpace.basisFun I ℂ).toBasis (EuclideanSpace.basisFun I ℂ).toBasis]
    exact h
  have he (k : Fin (finrank ℂ K)) :
      ‖(H-A)ᴴ.toEuclideanLin (v k)‖^2 = (Fintype.card I : ℝ) := by
    have hk : Aᴴ.toEuclideanLin (v k) = 0 := (b k).prop
    rw [conjTranspose_sub, map_sub, LinearMap.sub_apply, hk, sub_zero]
    exact scaled_norm H hH (v k) (hv.norm_eq_one k)
  calc
    _ = ∑ k, ‖(H-A)ᴴ.toEuclideanLin (v k)‖^2 := by
      simp_rw [he]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have h : (A.rank : ℝ) + finrank ℂ K = Fintype.card I := by exact_mod_cast hdim
      rw [show (Fintype.card I : ℝ) - A.rank = finrank ℂ K by linarith]
    _ ≤ _ := by
      simp_rw [PiLp.norm_sq_eq_of_L2]
      rw [sum_comm, sum_comm (f := fun i j => ‖H i j - A i j‖^2)]
      exact sum_le_sum (fun j _ => column (H-A) v hv j)

/-- The rank lower bound holds for all entrywise errors and includes an
empty index type. It is informative for η < 1 when I is nonempty. -/
theorem lower_bound (H A : Matrix I I ℂ) {η : ℝ}
    (hH : H * Hᴴ = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ))
    (he : ∀ i j, ‖H i j - A i j‖ ≤ η) :
    (1 - η^2) * (Fintype.card I : ℝ) ≤ (A.rank : ℝ) := by
  by_cases h : Fintype.card I = 0
  · simp [h]
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero h
  have hupper : (∑ i, ∑ j, ‖H i j - A i j‖^2) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * η^2) := by
    refine (sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (he i j) 2))).trans_eq ?_
    simp [nsmul_eq_mul]
  have hle := le_of_mul_le_mul_left ((frobenius_lower H A hH).trans hupper) hn
  linarith

end
end Paper.Seeded.WalshRank
