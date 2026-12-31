import Paper.ReviewSlideSign
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# SM S3, line 686. Spectrum of a nonidentity two-qubit Pauli

The existing orbit proof uses anticommutation. Specializing that proof to
`Z ⊗ I` provides a diagonal representative without assuming the spectral
claim. Its characteristic polynomial records both multiplicities.
-/

set_option autoImplicit false
namespace Paper.ReleasePauliSpectrum
open FinalLayer Matrix Polynomial

private theorem charpoly_conjugate (U : Gate EdgeSpace) (A : Mat EdgeSpace) :
    (conjugate U A).charpoly = A.charpoly := by
  let φ := (C : ℂ →+* ℂ[X]).mapMatrix (m := EdgeSpace)
  have hu : φ (star U.val) * φ U.val = 1 := by
    rw [← map_mul, (unitary.mem_iff.mp U.property).1, map_one]
  have h : (conjugate U A).charmatrix =
      φ (star U.val) * A.charmatrix * φ U.val := by
    change scalar EdgeSpace X - φ (star U.val * A * U.val) =
      φ (star U.val) * (scalar EdgeSpace X - φ A) * φ U.val
    rw [map_mul, map_mul, mul_sub, sub_mul,
      ← (Matrix.scalar_commute X (Commute.all _) (φ (star U.val))).eq,
      Matrix.mul_assoc (scalar EdgeSpace X), hu, mul_one]
  rw [Matrix.charpoly, h, Matrix.det_mul, Matrix.det_mul,
    mul_comm _ A.charmatrix.det, mul_assoc, ← Matrix.det_mul, hu, Matrix.det_one, mul_one]
  rfl

private theorem reference :
    (pauli2 (3,0)).charpoly = (X - 1)^2 * (X + 1)^2 := by
  have hz : (pauli2 (3,0)).charmatrix =
      diagonal (fun i : EdgeSpace => if i.1 = 0 then (X - 1 : ℂ[X]) else X + 1) := by
    apply Matrix.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases k <;> by_cases h : j = l <;>
      simp [charmatrix_apply, pauli2, pauli, diagonal_apply, Matrix.one_apply, h]
  rw [Matrix.charpoly, hz, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp [Qubit, Fin.prod_univ_two, sq]

variable {p : PairLabel}

/-- Every phase-free Pauli pair other than I ⊗ I has the same characteristic polynomial. -/
theorem characteristic (hp : p ≠ (0,0)) :
    (pauli2 p).charpoly = (X - 1)^2 * (X + 1)^2 := by
  obtain ⟨U,hU⟩ := ReviewSlide.Pauli.physical_orbit hp (by decide : ((3,0) : PairLabel) ≠ (0,0))
  rw [← charpoly_conjugate U.val, hU, reference]

/-- The full multiset rules out any other eigenvalues. -/
theorem spectrum (hp : p ≠ (0,0)) :
    (pauli2 p).charpoly.roots = ({1,1,-1,-1} : Multiset ℂ) := by
  rw [characteristic hp]
  convert Polynomial.roots_multiset_prod_X_sub_C ({1,1,-1,-1} : Multiset ℂ) using 2
  simp [sq, mul_assoc]

/-- Both signs have algebraic multiplicity two, as used in the Haar twirl. -/
theorem multiplicities (hp : p ≠ (0,0)) :
    rootMultiplicity 1 (pauli2 p).charpoly = 2 ∧
    rootMultiplicity (-1) (pauli2 p).charpoly = 2 := by
  classical
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, spectrum hp]
  norm_num

end Paper.ReleasePauliSpectrum
