import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Kronecker
import Paper.Seeded.WalshRank

/-!
# The paired-parity observable

SM S7, "Beyond tensor products". We group 2m bits into two m-bit strings.
The matrix of function values is a Walsh–Hadamard matrix. We distinguish
it from the diagonal observable, which acts on the joint system. The norm
on operators here is the Euclidean operator norm.
-/

set_option autoImplicit false
namespace Paper.Seeded.PairedParity

open Finset Matrix
open scoped Matrix.L2OpNorm Kronecker

noncomputable section

abbrev Bits (m : ℕ) := Fin m → Bool

/-- The local sign flips exactly when both bits are true. -/
def sign (a b : Bool) : ℂ := (-1) ^ (a.toNat * b.toNat)

def H (m : ℕ) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun x y => ∏ i, sign (x i) (y i)

variable {m r : ℕ}

/-- Agreement with the formula for the function in the paper. -/
theorem H_apply (x y : Bits m) :
    H m x y = (-1 : ℂ) ^ ∑ i, (x i).toNat * (y i).toNat :=
  prod_pow_eq_pow_sum univ (fun i => (x i).toNat * (y i).toNat) (-1 : ℂ)

theorem card_bits (m : ℕ) : Fintype.card (Bits m) = 2^m := by
  simp [Bits, Fintype.card_fun]

theorem sign_orthogonal (a b : Bool) :
    (∑ z : Bool, sign a z * star (sign b z)) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sign, Fintype.sum_bool]

/-- Each coordinate contributes two on the diagonal. A single coordinate
of disagreement is enough to make the entire sum vanish. -/
theorem orthogonal (m : ℕ) :
    H m * (H m)ᴴ = (Fintype.card (Bits m) : ℂ) • (1 : Matrix (Bits m) (Bits m) ℂ) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => sign (x i) z * star (sign (y i) z))]
  simp_rw [sign_orthogonal]
  by_cases h : x = y
  · subst y
    simp [card_bits]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h, mul_zero]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- A sum of r outer products factors through a space of dimension r. -/
theorem rank_le (g h : Fin r → Bits m → ℂ) :
    (Matrix.of fun x y => ∑ k, g k x * h k y).rank ≤ r := by
  let G := Matrix.of fun x k => g k x
  let B := Matrix.of fun k y => h k y
  have he : (Matrix.of fun x y => ∑ k, g k x * h k y) = G * B := by
    ext x y
    rw [Matrix.mul_apply]
    rfl
  rw [he]
  exact (Matrix.rank_mul_le_left G B).trans (G.rank_le_card_width.trans_eq (Fintype.card_fin r))

abbrev Half (m : ℕ) := Matrix (Bits m) (Bits m) ℂ
abbrev Joint (m : ℕ) := Matrix (Bits m × Bits m) (Bits m × Bits m) ℂ

/-- The diagonal observable on the two halves. -/
def observable (m : ℕ) : Joint m := Matrix.diagonal fun xy => H m xy.1 xy.2

/-- Rearrange the diagonal of the joint operator into a matrix indexed by halves. -/
def values (B : Joint m) : Half m := Matrix.of fun x y => B (x,y) (x,y)

/-- Even arbitrary, possibly nondiagonal, operators on each half give
at most rank r after extracting and rearranging the diagonal. -/
theorem product_rank (P Q : Fin r → Half m) :
    (values (∑ k, P k ⊗ₖ Q k)).rank ≤ r := by
  have he : values (∑ k, P k ⊗ₖ Q k) =
      Matrix.of fun x y => ∑ k, P k x x * Q k y y := by
    ext x y
    simp only [values, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [he]
  exact rank_le (fun k x => P k x x) (fun k y => Q k y y)

/-- Evaluate a unit coordinate vector, then bound one component of its image. -/
theorem entry_le_opNorm {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (i j : I) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  have hx := (PiLp.norm_apply_le _ i).trans h
  change ‖(A *ᵥ Pi.single j 1) i‖ ≤ _ at hx
  simpa only [Matrix.mulVec_single_one, Matrix.transpose_apply] using hx

theorem diagonal_error (B : Joint m) {η : ℝ} (he : ‖observable m - B‖ ≤ η)
    (x y : Bits m) : ‖H m x y - values B x y‖ ≤ η := by
  have h := (entry_le_opNorm (observable m - B) (x,y) (x,y)).trans he
  simpa only [observable, Matrix.sub_apply, Matrix.diagonal_apply_eq, values, Matrix.of_apply]
    using h

/-- Full rank is the zero-error case of the approximation bound. -/
theorem full_rank (m : ℕ) : (H m).rank = 2^m := by
  apply le_antisymm ((H m).rank_le_card_width.trans_eq (card_bits m))
  have h := WalshRank.lower_bound (H m) (H m) (η := 0) (orthogonal m) (by simp)
  rw [card_bits] at h
  norm_num at h
  exact_mod_cast h

/-- The operator norm estimate and rank argument work even if the two
factors are general matrices acting on their respective halves. -/
theorem lower_bound (P Q : Fin r → Half m) {η : ℝ}
    (he : ‖observable m - ∑ k, P k ⊗ₖ Q k‖ ≤ η) :
    (1 - η^2) * (2 : ℝ)^m ≤ (r : ℝ) := by
  have h := WalshRank.lower_bound (H m) _ (orthogonal m) (diagonal_error _ he)
  rw [card_bits, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.trans (Nat.cast_le.mpr (product_rank P Q))

/-- Main text, product-operator approximation at error 1/2. -/
theorem half_error (P Q : Fin r → Half m)
    (he : ‖observable m - ∑ k, P k ⊗ₖ Q k‖ ≤ 1/2) :
    3/4 * (2 : ℝ)^m ≤ (r : ℝ) := by
  have h := lower_bound P Q he
  norm_num at h ⊢
  exact h

/-- Tensor product within one half, written in its computational basis. -/
def tensorHalf (A : Fin m → Matrix Bool Bool ℂ) : Half m :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Specialize to products of single-qubit factors on all 2m sites. -/
theorem site_products (P Q : Fin r → Fin m → Matrix Bool Bool ℂ) {η : ℝ}
    (he : ‖observable m - ∑ k, tensorHalf (P k) ⊗ₖ tensorHalf (Q k)‖ ≤ η) :
    (1 - η^2) * (2 : ℝ)^m ≤ (r : ℝ) :=
  lower_bound (fun k => tensorHalf (P k)) (fun k => tensorHalf (Q k)) he

end
end Paper.Seeded.PairedParity
