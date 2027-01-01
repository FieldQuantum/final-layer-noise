import Paper.ReviewSlideCovariance

/-!
# A one-wire sign reversal and the special-unitary Pauli orbit
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Pauli
open Finset MeasureTheory FinalLayer Matrix Paper.AllToAll Paper.HaarMeasure
open scoped Kronecker Classical
noncomputable section

open Paper.SpecialUnitary

def sign (s q : PairLabel) : ℝ := commSign s.1 q.1 * commSign s.2 q.2

def gate (s : PairLabel) : Gate EdgeSpace :=
  ⟨pauli2 s,unitary.mem_iff.mpr (by rw [pauli2_star,pauli2_sq]; exact ⟨rfl,rfl⟩)⟩

theorem flip_single (s q : PLabel) :
    pauli s * pauli q * pauli s = (commSign s q : ℂ) • pauli q := by
  rw [Matrix.mul_assoc,commSign_mul,Matrix.mul_smul,← Matrix.mul_assoc,pauli_sq,one_mul]

theorem flip (s q : PairLabel) :
    pauli2 s * pauli2 q * pauli2 s = (sign s q : ℂ) • pauli2 q := by
  rw [pauli2,pauli2,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    flip_single,flip_single,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,sign,
    Complex.ofReal_mul]

theorem sign_reversal {q q' : PairLabel} (hne : q ≠ q') :
    ∃ s : PairLabel, (s.1 = 0 ∨ s.2 = 0) ∧ sign s q * sign s q' = -1 := by
  by_cases h : q.1 = q'.1
  · obtain ⟨c,hc⟩ := opposite_sign (show q.2 ≠ q'.2 from fun he => hne (Prod.ext h he))
    refine ⟨(0,c),Or.inl rfl,?_⟩
    simpa [sign,commSign] using hc
  · obtain ⟨c,hc⟩ := opposite_sign h
    refine ⟨(c,0),Or.inr rfl,?_⟩
    simpa [sign,commSign] using hc

theorem anticommute {q q' : PairLabel} (hne : q ≠ q') :
    ∃ s : PairLabel, (s.1 = 0 ∨ s.2 = 0) ∧
      pauli2 s * (pauli2 q * pauli2 q') = -((pauli2 q * pauli2 q') * pauli2 s) := by
  obtain ⟨s,hs,he⟩ := sign_reversal hne
  refine ⟨s,hs,?_⟩
  have hf := congrArg₂ (· * ·) (flip s q) (flip s q')
  dsimp only at hf
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,he,
    Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul] at hf
  have hh := congrArg (fun A => A * pauli2 s) hf
  dsimp only at hh
  have hsq (A : Mat EdgeSpace) : pauli2 s * (pauli2 s * A) = A := by
    rw [← Matrix.mul_assoc,pauli2_sq,one_mul]
  simp only [neg_mul,Matrix.mul_assoc,pauli2_sq,mul_one,hsq] at hh
  simpa only [Matrix.mul_assoc] using hh

theorem coeff_shift (a q s : PairLabel) (U : Gate EdgeSpace) :
    r a q (U * gate s) = sign s q * r a q U := by
  have h (A : Mat EdgeSpace) :
      (pauli2 q * conjugate (gate s) A).trace =
      ((sign s q : ℂ) * (pauli2 q * A).trace) := by
    simp only [conjugate,gate,pauli2_star]
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,flip,Matrix.smul_mul,trace_smul,
      smul_eq_mul]
  rw [r,r,coefficient,coefficient,compose_gate,h,Complex.re_ofReal_mul,mul_div_assoc]

theorem cross_zero (a : PairLabel) {q q' : PairLabel} (hne : q ≠ q') :
    (∫ U, r a q U * r a q' U ∂haarU4) = 0 := by
  obtain ⟨s,_,hs⟩ := sign_reversal hne
  have hp : MeasurePreserving (MeasurableEquiv.mulRight (gate s)) haarU4 haarU4 :=
    measurePreserving_mul_right haarU4 _
  have he := hp.integral_comp' (fun U => r a q U * r a q' U)
  change (∫ U, r a q (U*gate s) * r a q' (U*gate s) ∂haarU4) = _ at he
  simp_rw [coeff_shift,mul_mul_mul_comm (sign s q) _ (sign s q'),hs] at he
  rw [integral_const_mul] at he
  linarith

theorem physical_orbit {a b : PairLabel} (ha : a ≠ (0,0)) (hb : b ≠ (0,0)) :
    ∃ S : SU4, conjugate S.val (pauli2 a) = pauli2 b := by
  obtain ⟨U,hU⟩ := pauli2_orbit a ha
  obtain ⟨V,hV⟩ := pauli2_orbit b hb
  have hh := congrArg (conjugate V⁻¹) (hU.trans hV.symm)
  rw [← compose_gate,← compose_gate,mul_inv_cancel] at hh
  have hh' : conjugate (U*V⁻¹) (pauli2 a) = pauli2 b := by simpa [conjugate] using hh
  obtain ⟨S,z,hz,hS⟩ := representative (U*V⁻¹)
  have hp : star z * z = 1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
  refine ⟨S,?_⟩
  rw [conjugate,hS,star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    hp,one_smul]
  exact hh'

theorem physical_diagonal {a q : PairLabel} (ha : a ≠ (0,0)) (hq : q ≠ (0,0)) :
    (∫ U, r a q U.val ^ 2 ∂haarSU4) = 1/15 := by
  simp_rw [sq]
  rw [physical_covariance ha,if_pos ⟨rfl,hq⟩]

end
end Paper.ReviewSlide.Pauli
