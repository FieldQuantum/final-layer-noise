import Paper.AllToAllOrthogonal
import Paper.AllToAllPhysical

/-!
# Real expansion coefficients of a conjugated Pauli, their normalization and trace
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Pauli
open Finset MeasureTheory FinalLayer Matrix Paper.AllToAll Paper.HaarMeasure
open scoped Kronecker Classical
noncomputable section

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T]

def coefficient (d : ℕ) (P A : Mat D) := (P * A).trace.re / d

omit [DecidableEq D] in
theorem real_coeff {P A : Mat D} (hP : star P = P) (hA : star A = A) (d : ℕ) :
    (coefficient d P A : ℂ) = (P * A).trace / d := by
  have hr : (((P * A).trace.re : ℝ) : ℂ) = (P * A).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose,hA,hP,trace_mul_comm]
  rw [coefficient,Complex.ofReal_div,hr,Complex.ofReal_natCast]

theorem resolution {d : ℕ} (P : T → Mat D)
    (frame : ∑ q, P q ⊗ₖ P q = d • copySwap D) (A : Mat D) :
    ∑ q, (P q * A).trace • P q = (d : ℂ) • A := by
  have hentry (x y i j : D) : ∑ q, P q x y * P q i j =
      if x = j ∧ i = y then (d : ℂ) else 0 := by
    have hh := congrArg (fun B : Mat (D × D) => B (x,i) (y,j)) frame
    simpa [Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,copySwap,smul_ite] using hh
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,diag_apply,
    Matrix.mul_apply,Finset.sum_mul]
  have hs (q : T) (x y : D) : P q x y * A y x * P q i j = P q x y * P q i j * A y x := by ring
  simp only [hs]
  rw [sum_comm]
  simp_rw [show ∀ x, (∑ q, ∑ y, P q x y * P q i j * A y x) =
      ∑ y, (∑ q, P q x y * P q i j) * A y x from fun x => by rw [sum_comm]; simp_rw [sum_mul]]
  simp [hentry,ite_mul,ite_and]

theorem expansion {d : ℕ} (hd : 0 < d) (P : T → Mat D)
    (frame : ∑ q, P q ⊗ₖ P q = d • copySwap D) (hP : ∀ q, star (P q) = P q)
    {A : Mat D} (hA : star A = A) :
    ∑ q, (coefficient d (P q) A : ℂ) • P q = A := by
  have hz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp_rw [real_coeff (hP _) hA,div_eq_inv_mul,← smul_smul]
  rw [← Finset.smul_sum,resolution _ frame,inv_smul_smul₀ hz]

theorem norm {d : ℕ} (hd : 0 < d) (hc : Fintype.card D = d) (P : T → Mat D)
    (frame : ∑ q, P q ⊗ₖ P q = d • copySwap D) (hP : ∀ q, star (P q) = P q)
    {A : Mat D} (hA : star A = A) (ha : A * A = 1) :
    ∑ q, coefficient d (P q) A ^ 2 = 1 := by
  have hz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he := congrArg (fun B : Mat D => (B * A).trace) (expansion hd P frame hP hA)
  dsimp only at he
  rw [Matrix.sum_mul,trace_sum,ha,trace_one,hc] at he
  have hq (q : T) : (((coefficient d (P q) A : ℂ) • P q) * A).trace =
      (coefficient d (P q) A : ℂ)^2 * d := by
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,real_coeff (hP _) hA]
    field_simp
    ring
  simp_rw [hq] at he
  rw [← Finset.sum_mul] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp_rw [Complex.ofReal_pow]
  exact mul_right_cancel₀ hz (by rw [one_mul]; exact he)

theorem rotated_star {P : Mat D} (hP : star P = P) (U : Gate D) :
    star (conjugate U P) = conjugate U P := by
  simp only [conjugate,Matrix.star_mul,star_star,hP,mul_assoc]

theorem rotated_sq {P : Mat D} (hP : P * P = 1) (U : Gate D) :
    conjugate U P * conjugate U P = 1 := by
  unfold conjugate
  rw [Matrix.mul_assoc _ U.val,← Matrix.mul_assoc U.val,← Matrix.mul_assoc U.val,
    (show U.val * star U.val = 1 from U.prop.2),one_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ P P,hP,
    mul_one,(show star U.val * U.val = 1 from U.prop.1)]

theorem orthogonal (a b : PLabel) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  by_cases hab : a = b
  · simp [hab,pauli_sq,trace_one,Qubit]
  rw [if_neg hab]
  by_cases ha : a = 0
  · subst a
    rw [pauli_zero,one_mul]
    fin_cases b <;> first | contradiction | simp [pauli,Matrix.trace,Fin.sum_univ_two]
  by_cases hb : b = 0
  · subst b
    rw [pauli_zero,mul_one]
    fin_cases a <;> first | contradiction | simp [pauli,Matrix.trace,Fin.sum_univ_two]
  have he := congrArg Matrix.trace (pauli_anti a b ha hb hab)
  rw [trace_neg,trace_mul_comm (pauli b)] at he
  apply (mul_eq_zero.mp (show (2:ℂ)*(pauli a * pauli b).trace = 0 from by
    rw [two_mul,← sub_neg_eq_add,sub_eq_zero]; exact he)).resolve_left (by norm_num)

theorem orthogonal_pair (a b : PairLabel) :
    (pauli2 a * pauli2 b).trace = if a = b then 4 else 0 := by
  rw [pauli2,pauli2,← Matrix.mul_kronecker_mul,trace_kronecker,orthogonal,orthogonal]
  simp only [Prod.ext_iff]
  split_ifs <;> norm_num <;> tauto

def r (a q : PairLabel) (U : Gate EdgeSpace) :=
  coefficient 4 (pauli2 q) (conjugate U (pauli2 a))

theorem r_trace (a q : PairLabel) (U : Gate EdgeSpace) :
    (r a q U : ℂ) = (pauli2 q * conjugate U (pauli2 a)).trace / 4 := by
  simpa [r] using real_coeff (pauli2_star q) (rotated_star (pauli2_star a) U) 4

theorem r_expand (a : PairLabel) (U : Gate EdgeSpace) :
    conjugate U (pauli2 a) = ∑ q, (r a q U : ℂ) • pauli2 q :=
  (expansion (by decide : 0 < 4) pauli2 pair_frame pauli2_star
    (rotated_star (pauli2_star a) U)).symm

theorem r_norm (a : PairLabel) (U : Gate EdgeSpace) :
    ∑ q, r a q U ^ 2 = 1 :=
  norm (by decide : 0 < 4) (by simp [EdgeSpace,Qubit]) pauli2 pair_frame pauli2_star
    (rotated_star (pauli2_star a) U) (rotated_sq (pauli2_sq a) U)

theorem r_zero {a : PairLabel} (ha : a ≠ (0,0)) (U : Gate EdgeSpace) :
    r a (0,0) U = 0 := by
  have hz := orthogonal_pair (0,0) a
  rw [if_neg (Ne.symm ha),pauli2_zero,one_mul] at hz
  rw [r,coefficient,pauli2_zero,one_mul,conjugate,trace_mul_cycle,
    (show U.val * star U.val = 1 from U.prop.2),one_mul,hz]
  simp

end
end Paper.ReviewSlide.Pauli
