import Paper.ReviewSlidePauli

/-!
# The exact covariance matrix of the real Pauli coefficients
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Pauli
open Finset MeasureTheory FinalLayer Matrix Paper.AllToAll Paper.HaarMeasure
open scoped Kronecker Classical
noncomputable section

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

def test (d : ℕ) (B C : Mat D) : MatrixTest D where
  toFun M := ((B ⊗ₖ C) * M).trace.re / (d : ℝ)^2
  map_zero' := by simp
  map_add' X Y := by simp [mul_add,add_div]

omit [DecidableEq D] in
theorem test_tensor {d : ℕ} {A B C : Mat D}
    (ha : star A = A) (hb : star B = B) (hc : star C = C) :
    test d B C (A ⊗ₖ A) = coefficient d B A * coefficient d C A := by
  change (((B ⊗ₖ C) * (A ⊗ₖ A)).trace.re / (d : ℝ)^2) = _
  rw [← Matrix.mul_kronecker_mul,trace_kronecker]
  have hr (X : Mat D) (hX : star X = X) : (X * A).trace = ((X*A).trace.re : ℂ) := by
    symm
    apply Complex.conj_eq_iff_re.mp
    rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose,ha,hX,trace_mul_comm]
  rw [hr B hb,hr C hc,← Complex.ofReal_mul,Complex.ofReal_re,coefficient,coefficient,
    div_mul_div_comm,sq]

theorem test_probe {d : ℕ} {A B C : Mat D} (U : Gate D)
    (ha : star A = A) (hb : star B = B) (hc : star C = C) :
    probe (test d B C) A U =
      coefficient d B (conjugate U A) * coefficient d C (conjugate U A) := by
  rw [probe,copies_tensor]
  exact test_tensor (rotated_star ha U) hb hc

theorem continuous_coeff (A B : Mat D) (d : ℕ) :
    Continuous (fun U : Gate D => coefficient d B (conjugate U A)) := by
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  have hm : Continuous (fun U : Gate D => B * (star U.val * A * U.val)) :=
    continuous_const.mul (((continuous_star.comp continuous_subtype_val).mul continuous_const).mul
      continuous_subtype_val)
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hm)

theorem continuous_probe {d : ℕ} {A B C : Mat D}
    (ha : star A = A) (hb : star B = B) (hc : star C = C) :
    Continuous (probe (test d B C) A) := by
  simp_rw [show probe (test d B C) A = fun U =>
    coefficient d B (conjugate U A) * coefficient d C (conjugate U A) from
      funext fun U => test_probe U ha hb hc]
  exact (continuous_coeff _ _ _).mul (continuous_coeff _ _ _)

theorem frame_average {d : ℕ} (hd : 0 < d) (P : T → Mat D)
    (frame : ∑ q, P q ⊗ₖ P q = d • copySwap D) (hP : ∀ q, star (P q) = P q)
    (orth : ∀ a b, (P a * P b).trace = if a = b then (d:ℂ) else 0)
    (o e : T) (hz : P o = 1) (horb : ∀ t, t ≠ o → related (P t) (P e))
    {a : T} (ha : a ≠ o) (b c : T) :
    ((Fintype.card T - 1 : ℕ) : ℝ) *
      (∫ U, coefficient d (P b) (conjugate U (P a)) *
          coefficient d (P c) (conjugate U (P a)) ∂gateHaar D) =
      if b = c ∧ b ≠ o then 1 else 0 := by
  let F := test d (P b) (P c)
  have hh := haar_frame F P o e d hz horb frame
    (fun p => continuous_integrable_gateHaar (continuous_probe (d := d) (hP p) (hP b) (hP c)))
    a ha
  have hprobe : probe F (P a) = fun U =>
      coefficient d (P b) (conjugate U (P a)) * coefficient d (P c) (conjugate U (P a)) :=
    funext fun U => test_probe U (hP a) (hP b) (hP c)
  rw [hprobe] at hh
  have hc (q t : T) : coefficient d (P q) (P t) = if q = t then 1 else 0 := by
    rw [coefficient,orth]
    split <;> simp [hd.ne']
  have hsum : ∑ q, F (P q ⊗ₖ P q) = (d : ℝ) * F (copySwap D) := by
    rw [← map_sum,frame,map_nsmul,nsmul_eq_mul]
  have htest (q : T) : F (P q ⊗ₖ P q) = (if b = q then 1 else 0) *
      (if c = q then 1 else 0) := by
    rw [show F = test d (P b) (P c) from rfl, test_tensor (hP q) (hP b) (hP c),hc,hc]
  have hzero := htest o
  rw [hz,one_kronecker_one] at hzero
  rw [hh,← hsum,hzero]
  simp_rw [htest,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq,if_pos (mem_univ _)]
  by_cases hbo : b = o
  · subst b
    simp
  · simp [hbo,eq_comm]

theorem haar_covariance {a : PairLabel} (ha : a ≠ (0,0)) (b c : PairLabel) :
    (∫ U, r a b U * r a c U ∂haarU4) = if b = c ∧ b ≠ (0,0) then 1/15 else 0 := by
  have h := frame_average (by decide : 0 < 4) pauli2 pair_frame pauli2_star
    (by simpa using orthogonal_pair) (0,0) (1,0) pauli2_zero pauli2_orbit ha b c
  change _ * (∫ U, r a b U * r a c U ∂haarU4) = _ at h
  rw [show ((Fintype.card PairLabel - 1 : ℕ) : ℝ) = 15 by norm_num [PairLabel,PLabel]] at h
  split_ifs at h ⊢ <;> linarith

open Paper.SpecialUnitary

theorem physical_covariance {a : PairLabel} (ha : a ≠ (0,0)) (b c : PairLabel) :
    (∫ U, r a b U.val * r a c U.val ∂haarSU4) =
      if b = c ∧ b ≠ (0,0) then 1/15 else 0 := by
  let F := test 4 (pauli2 b) (pauli2 c)
  have hf (U : Gate EdgeSpace) : probe F (pauli2 a) U = r a b U * r a c U :=
    test_probe U (pauli2_star a) (pauli2_star b) (pauli2_star c)
  have h := single_gate_transfer
    (continuous_probe (d := 4) (pauli2_star a) (pauli2_star b) (pauli2_star c))
    (fun _ _ _ hz hw => congrArg F (rotateCopies_phase _ hz hw))
  change (∫ U, probe F (pauli2 a) U.val ∂haarSU4) = (∫ U, probe F (pauli2 a) U ∂haarU4) at h
  simp_rw [hf] at h
  exact h.trans (haar_covariance ha b c)

end
end Paper.ReviewSlide.Pauli
