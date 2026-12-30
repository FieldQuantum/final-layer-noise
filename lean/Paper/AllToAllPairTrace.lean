import Paper.AllToAllLocalTrace

/-! # The two-copy Haar update and its two invariant trace tests in S8

Integrating entries gives an operator identity from the real additive
tests of FinalLayer. The two traces are preserved separately for each
unitary, so the check of the two coefficients can use just these
invariances and membership in the span of the identity and full swap. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.HaarMeasure
open scoped Kronecker
noncomputable section

/-- Entrywise average of conjugation on a pair of copies. -/
def pairTwirl (M : Mat PairCopies) : Mat PairCopies :=
  Matrix.of fun i j => ∫ U, rotateCopies U M i j ∂haarU4

theorem pairTwirl_fixed :
    pairTwirl 1 = 1 ∧ pairTwirl (copySwap EdgeSpace) = copySwap EdgeSpace := by
  constructor <;> ext i j <;> simp [pairTwirl,copies_one,copies_swap]

theorem continuous_pair_rotate (M : Mat PairCopies) (i j : PairCopies) :
    Continuous (fun U : Gate EdgeSpace => rotateCopies U M i j) := by
  simp only [rotateCopies, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  have hc (x y : EdgeSpace) : Continuous (fun U : Gate EdgeSpace => U.val x y) :=
    (continuous_apply y).comp ((continuous_apply x).comp continuous_subtype_val)
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_finset_sum _ fun _ _ =>
      ((hc _ _).star.mul (hc _ _).star).mul continuous_const).mul ((hc _ _).mul (hc _ _))

theorem integrable_pair_rotate (M : Mat PairCopies) (i j : PairCopies) :
    Integrable (fun U : Gate EdgeSpace => rotateCopies U M i j) haarU4 :=
  (continuous_pair_rotate M i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem trace_rotate_pair (U : Gate EdgeSpace) (M : Mat PairCopies) :
    (rotateCopies U M).trace = M.trace := by
  have h : U.val * star U.val = 1 := unitary.coe_mul_star_self U
  rw [rotateCopies,Matrix.trace_mul_cycle,← Matrix.mul_kronecker_mul,h,
    Matrix.one_kronecker_one,one_mul]

theorem swap_rotate_pair (U : Gate EdgeSpace) (M : Mat PairCopies) :
    copySwap EdgeSpace * rotateCopies U M = rotateCopies U (copySwap EdgeSpace * M) := by
  rw [rotateCopies,rotateCopies,← mul_assoc,← mul_assoc,← swap_commute,mul_assoc
    (_ ⊗ₖ _) (copySwap EdgeSpace) M]

theorem pairTwirl_trace (M : Mat PairCopies) : (pairTwirl M).trace = M.trace := by
  calc
    _ = ∫ U, (rotateCopies U M).trace ∂haarU4 := by
      simp only [pairTwirl,Matrix.trace,Matrix.diag_apply,Matrix.of_apply]
      rw [integral_finset_sum _ (fun i _ => integrable_pair_rotate M i i)]
    _ = _ := by simp [trace_rotate_pair]

theorem pairTwirl_swap (M : Mat PairCopies) :
    copySwap EdgeSpace * pairTwirl M = pairTwirl (copySwap EdgeSpace * M) := by
  ext i j
  simp only [pairTwirl,Matrix.of_apply,← swap_rotate_pair,Matrix.mul_apply]
  rw [integral_finset_sum _ fun k _ => (integrable_pair_rotate M k j).const_mul _]
  simp_rw [integral_const_mul]

/-- The trace equations alone determine both coefficients of any such
representation of the averaged single-wire swap. -/
theorem pairTwirl_coefficients (b : Bool) (x y : ℂ)
    (h : pairTwirl (wireSwap b) = x • (1 : Mat PairCopies) + y • copySwap EdgeSpace) :
    16 * x + 4 * y = 8 ∧ 4 * x + 16 * y = 8 ∧ x = 2/5 ∧ y = 2/5 := by
  have ht := pairTwirl_trace (wireSwap b)
  have hs := pairTwirl_trace (copySwap EdgeSpace * wireSwap b)
  rw [h] at ht
  rw [← pairTwirl_swap,h] at hs
  obtain ⟨hx,hy⟩ := local_trace_coefficients b x y ht hs
  norm_num [hx,hy]

/-- The finite-dimensional additive probes give both the real and the
imaginary part of each entry. -/
theorem pairTwirl_projection (b : Bool) (L : ℂ →L[ℝ] ℝ) (i j : PairCopies) :
    L (pairTwirl (wireSwap b) i j) =
      (2/5:ℝ) * (L ((1 : Mat PairCopies) i j) + L (copySwap EdgeSpace i j)) := by
  let F : MatrixTest EdgeSpace := {
    toFun := fun M => L (M i j)
    map_zero' := map_zero L
    map_add' := fun A B => map_add L (A i j) (B i j) }
  have hc (p : PairLabel) : Continuous (probe F (pauli2 p)) :=
    L.continuous.comp (continuous_pair_rotate _ i j)
  exact (L.integral_comp_comm (integrable_pair_rotate (wireSwap b) i j)).symm.trans
    (concrete_haar_swap_update F hc b)

/-- Matrix form of the Haar average for either single-wire interchange. -/
theorem pairTwirl_wire (b : Bool) :
    pairTwirl (wireSwap b) = (2/5:ℂ) • (1 : Mat PairCopies) +
      (2/5:ℂ) • copySwap EdgeSpace := by
  ext i j
  apply Complex.ext
  · have h := pairTwirl_projection b Complex.reCLM i j
    simpa [Matrix.smul_apply,smul_eq_mul,mul_add] using h
  · have h := pairTwirl_projection b Complex.imCLM i j
    simpa [Matrix.smul_apply,smul_eq_mul,mul_add] using h

/-- The local retained-site test projects onto equal outcomes. -/
def siteEquality : Mat (Qubit × Qubit) :=
  Matrix.diagonal fun z => if z.1 = z.2 then 1 else 0

/-- Both local traces in the retained and discarded collision tests. -/
theorem site_traces (h : Bool) :
    (siteEquality * copySwap Qubit ^ h.toNat).trace = 2 ∧
    (copySwap Qubit ^ h.toNat).trace = 4 * (1/2 : ℂ) ^ h.toNat := by
  cases h <;> simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two] <;> norm_num [siteEquality,copySwap,Matrix.diagonal_mul,Matrix.one_apply]

end
end Paper.AllToAll
