import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Rank

/-!
S7, the Walsh observable and the number of product terms.

The observable acts on pairs of m-bit strings. Its diagonal, reshaped into a
matrix across the two halves, is H. The two matrices have different sizes.
We use the Euclidean operator norm on the observable and the sum of squared
entry norms on the reshaped matrix. The approximating operators are complex.
-/
set_option autoImplicit false
namespace Paper.WalshProduct
open Finset Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace Kronecker
noncomputable section

abbrev Bits (m : ℕ) := Fin m → Bool

theorem card_bits (m : ℕ) : Fintype.card (Bits m) = 2^m := by
  simp [Bits]

variable {m : ℕ}

/-- The real-valued function evaluated on the measurement record. -/
def value (x y : Bits m) : ℝ :=
  (-1 : ℝ) ^ (∑ i, (x i).toNat * (y i).toNat)

theorem abs_value (x y : Bits m) : |value x y| = 1 := by
  simp [value, abs_pow]

/-- The matrix of values with the two halves indexing rows and columns. -/
def H (m : ℕ) : Matrix (Bits m) (Bits m) ℂ := of fun x y => (value x y : ℂ)

private def factor (a b : Bool) : ℂ := (-1 : ℂ) ^ (a.toNat * b.toNat)

private theorem H_product (x y : Bits m) : H m x y = ∏ i, factor (x i) (y i) := by
  simp only [H, of_apply, value, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    factor, prod_pow_eq_pow_sum]

private theorem factor_gram (a b : Bool) :
    (∑ t : Bool, star (factor t a) * factor t b) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool, factor]

theorem H_hermitian (m : ℕ) : (H m)ᴴ = H m := by
  ext x y
  simp [H, value, Nat.mul_comm]

/-- Orthogonality, obtained by summing each bit of the shared index. -/
theorem H_gram (m : ℕ) : (H m)ᴴ * H m = (2^m : ℂ) • 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, H_product, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => star (factor t (x i)) * factor t (y i))]
  simp only [factor_gram]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h, smul_zero]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem H_rank (m : ℕ) : (H m).rank = 2^m := by
  have h : ((2^m : ℂ)⁻¹ • (H m)ᴴ) * H m = 1 := by
    rw [smul_mul_assoc, H_gram, inv_smul_smul₀ (by norm_num : (2^m : ℂ) ≠ 0)]
  apply le_antisymm ((H m).rank_le_card_width.trans_eq (card_bits m))
  have hle := rank_mul_le_right ((2^m : ℂ)⁻¹ • (H m)ᴴ) (H m)
  rwa [h, rank_one, card_bits] at hle

/-- Every vector is stretched by sqrt(2^m). -/
theorem H_energy (x : EuclideanSpace ℂ (Bits m)) :
    ‖toEuclideanLin (H m) x‖ ^ 2 = (2^m : ℝ) * ‖x‖ ^ 2 := by
  have hm : toEuclideanLin (H m)ᴴ (toEuclideanLin (H m) x) = (2^m : ℂ) • x := by
    rw [toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply,
      ← toLin_mul, H_gram, map_smul, toLin_one]
    rfl
  have hi : ⟪toEuclideanLin (H m) x, toEuclideanLin (H m) x⟫_ℂ =
      (2^m : ℂ) * ⟪x, x⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hm, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  push_cast
  exact hi

section Energy
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Squared Frobenius norm written as a sum, independent of the local
operator-norm instance on matrices. -/
def energy (D : Matrix I I ℂ) := ∑ i, ∑ j, ‖D i j‖ ^ 2

/-- Bessel's inequality on the conjugated rows bounds the energy on any
orthonormal family. No completion to a basis is needed. -/
theorem energy_on_family (D : Matrix I I ℂ) {v : J → EuclideanSpace ℂ I}
    (hv : Orthonormal ℂ v) :
    (∑ k, ‖toEuclideanLin D (v k)‖ ^ 2) ≤ energy D := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  let w : EuclideanSpace ℂ I := (WithLp.equiv 2 _).symm (star (D i))
  have he (k : J) : ⟪w, v k⟫_ℂ = toEuclideanLin D (v k) i := by
    change (v k) ⬝ᵥ star (star (D i)) = D i ⬝ᵥ (v k)
    rw [star_star, dotProduct_comm]
  calc
    _ = ∑ k, ‖⟪v k, w⟫_ℂ‖ ^ 2 := sum_congr rfl fun k _ => by
      rw [norm_inner_symm, he]
    _ ≤ ‖w‖ ^ 2 := hv.sum_inner_products_le w
    _ = _ := by
      rw [PiLp.norm_sq_eq_of_L2]
      apply sum_congr rfl
      intro j _
      change ‖star (D i j)‖ ^ 2 = _
      rw [norm_star]

/-- Rank-nullity in the Euclidean realization used by the norm estimates. -/
theorem rank_nullity (A : Matrix I I ℂ) :
    A.rank + finrank ℂ (LinearMap.ker (toEuclideanLin A)) = Fintype.card I := by
  rw [A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun I ℂ).toBasis
    (EuclideanSpace.basisFun I ℂ).toBasis, ← toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.finrank_range_add_finrank_ker, finrank_euclideanSpace]

omit [DecidableEq I] in
theorem energy_upper {D : Matrix I I ℂ} {η : ℝ} (h : ∀ i j, ‖D i j‖ ≤ η) :
    energy D ≤ (Fintype.card I : ℝ) ^ 2 * η ^ 2 := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, η ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Energy

/-- On the kernel of A, the error and H have identical actions. -/
theorem energy_lower (A : Matrix (Bits m) (Bits m) ℂ) :
    (2^m : ℝ) * (2^m - (A.rank : ℝ)) ≤ energy (H m - A) := by
  let K := LinearMap.ker (toEuclideanLin A)
  let b := stdOrthonormalBasis ℂ K
  let v := K.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℂ v := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have he (k : Fin (finrank ℂ K)) :
      ‖toEuclideanLin (H m - A) (v k)‖ ^ 2 = (2^m : ℝ) := by
    have hk : toEuclideanLin A (v k) = 0 := (b k).property
    rw [map_sub, LinearMap.sub_apply, hk, sub_zero, H_energy, hv.1, one_pow, mul_one]
  have ha := energy_on_family (H m - A) hv
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  have hdim : (A.rank : ℝ) + (finrank ℂ K : ℝ) = 2^m := by
    exact_mod_cast (rank_nullity A).trans (card_bits m)
  rw [show (2^m : ℝ) - (A.rank : ℝ) = finrank ℂ K by linarith, mul_comm]
  exact ha

/-- Approximate rank lower bound, valid over the complex field. -/
theorem rank_lower (A : Matrix (Bits m) (Bits m) ℂ) {η : ℝ}
    (h : ∀ i j, ‖H m i j - A i j‖ ≤ η) :
    (1 - η^2) * (2^m : ℝ) ≤ (A.rank : ℝ) := by
  have hu := energy_upper (D := H m - A) h
  rw [card_bits] at hu
  push_cast at hu
  have hle := (energy_lower A).trans hu
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^m)
  linarith

section Operators
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Test against two standard unit vectors. The matrix norm here and in the
approximation theorems is the operator norm on complex Euclidean space. -/
theorem entry_le_opNorm (D : Matrix I I ℂ) (i j : I) : ‖D i j‖ ≤ ‖D‖ := by
  let e := EuclideanSpace.single j (1 : ℂ)
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (D *ᵥ e)) i).trans
    (D.l2_opNorm_mulVec e)
  change ‖(D *ᵥ Pi.single j (1 : ℂ)) i‖ ≤ ‖D‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ at h
  rwa [mulVec_single_one, transpose_apply, EuclideanSpace.norm_single, norm_one, mul_one] at h

/-- Rearrange the diagonal entries across the bipartition. -/
def diagTable (D : Matrix (I × I) (I × I) ℂ) : Matrix I I ℂ :=
  of fun i j => D (i,j) (i,j)

omit [Fintype I] [DecidableEq I] in
/-- The diagonal of each product is an outer product, even if its two
factors are not diagonal or Hermitian. -/
theorem diagTable_sum (A B : J → Matrix I I ℂ) :
    diagTable (∑ j, A j ⊗ₖ B j) =
      (of fun i j => A j i i) * (of fun j k => B j k k) := by
  ext i k
  simp only [diagTable, of_apply, Matrix.sum_apply, Matrix.mul_apply, kronecker_apply]

omit [DecidableEq I] in
theorem diagTable_rank (A B : J → Matrix I I ℂ) :
    (diagTable (∑ j, A j ⊗ₖ B j)).rank ≤ Fintype.card J := by
  rw [diagTable_sum]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem diagTable_error (D F : Matrix (I × I) (I × I) ℂ) {η : ℝ} (h : ‖D - F‖ ≤ η)
    (i j : I) : ‖diagTable D i j - diagTable F i j‖ ≤ η :=
  (entry_le_opNorm (D - F) (i,j) (i,j)).trans h

omit [Fintype I] [DecidableEq I] in
private theorem star_tensor (U V : Matrix I I ℂ) :
    star (U ⊗ₖ V) = star U ⊗ₖ star V := by
  ext p q
  simp [Matrix.star_apply, kroneckerMap_apply, star_mul']

theorem tensor_unitary {U V : Matrix I I ℂ} (hU : U ∈ unitary (Matrix I I ℂ))
    (hV : V ∈ unitary (Matrix I I ℂ)) :
    U ⊗ₖ V ∈ unitary (Matrix (I × I) (I × I) ℂ) := by
  rw [unitary.mem_iff, star_tensor, ← mul_kronecker_mul, ← mul_kronecker_mul,
    unitary.star_mul_self_of_mem hU, unitary.star_mul_self_of_mem hV,
    unitary.mul_star_self_of_mem hU, unitary.mul_star_self_of_mem hV, one_kronecker_one]
  exact ⟨rfl,rfl⟩

/-- Conjugating to the measurement basis preserves the operator error and
the length of a sum of products. -/
theorem rotate_error {U V : Matrix I I ℂ} (hU : U ∈ unitary (Matrix I I ℂ))
    (hV : V ∈ unitary (Matrix I I ℂ)) (D : Matrix (I × I) (I × I) ℂ)
    (A B : J → Matrix I I ℂ) :
    ‖star (U ⊗ₖ V) * D * (U ⊗ₖ V) - ∑ j, A j ⊗ₖ B j‖ =
    ‖D - ∑ j, (U * A j * star U) ⊗ₖ (V * B j * star V)‖ := by
  have hP := tensor_unitary hU hV
  have hcancel := unitary.mul_star_self_of_mem hP
  rw [← CStarRing.norm_mem_unitary_mul _ hP, ← CStarRing.norm_mul_mem_unitary _
    (unitary.star_mem hP), Matrix.mul_sub, Matrix.sub_mul]
  have hmain : (U ⊗ₖ V) * (star (U ⊗ₖ V) * D * (U ⊗ₖ V)) * star (U ⊗ₖ V) = D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcancel, Matrix.one_mul, Matrix.mul_assoc,
      hcancel, Matrix.mul_one]
  rw [hmain, Matrix.mul_sum, Matrix.sum_mul]
  simp only [star_tensor, ← mul_kronecker_mul]

end Operators

/-- The observable in the computational basis. -/
def observable (m : ℕ) : Matrix (Bits m × Bits m) (Bits m × Bits m) ℂ :=
  diagonal fun p => H m p.1 p.2

theorem diagTable_observable (m : ℕ) : diagTable (observable m) = H m := by
  ext x y
  simp only [diagTable, of_apply, observable, diagonal_apply_eq]

/-- Operator error at most η forces at least (1−η²)2^m product terms. The
bound is useful for η < 1, and still holds for larger errors. -/
theorem product_lower {J : Type*} [Fintype J] (A B : J → Matrix (Bits m) (Bits m) ℂ)
    {η : ℝ} (h : ‖observable m - ∑ j, A j ⊗ₖ B j‖ ≤ η) :
    (1 - η^2) * (2^m : ℝ) ≤ Fintype.card J := by
  have he := diagTable_error (observable m) (∑ j, A j ⊗ₖ B j) h
  rw [diagTable_observable] at he
  exact (rank_lower _ he).trans (Nat.cast_le.mpr (diagTable_rank A B))

/-- S7, beyond tensor products. Each half may have an arbitrary unitary
change of basis, and every summand is an arbitrary product across the cut. -/
theorem product_basis_lower {r : ℕ} {U V : Matrix (Bits m) (Bits m) ℂ}
    (hU : U ∈ unitary (Matrix (Bits m) (Bits m) ℂ))
    (hV : V ∈ unitary (Matrix (Bits m) (Bits m) ℂ))
    (A B : Fin r → Matrix (Bits m) (Bits m) ℂ) {η : ℝ}
    (h : ‖star (U ⊗ₖ V) * observable m * (U ⊗ₖ V) - ∑ j, A j ⊗ₖ B j‖ ≤ η) :
    (1 - η^2) * (2^m : ℝ) ≤ r := by
  rw [rotate_error hU hV] at h
  simpa only [Fintype.card_fin] using
    product_lower (fun j => U * A j * star U) (fun j => V * B j * star V) h

end
end Paper.WalshProduct
